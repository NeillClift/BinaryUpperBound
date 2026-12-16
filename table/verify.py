"""Check firsts.csv, and optionally exercise all three scanner formats.

Python 3.10+, standard library. No arguments reads only firsts.csv.
With an executable and a raw table path, this also checks each reported
first against the length byte and tests three decoders through 18 bits.
"""
import argparse
import csv
import io
import math
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEADER = ['weight', 'first_lower', 'lower_count', 'first_upper', 'upper_count']
FLAMMENKAMP = (1, 3, 7, 29, 465, 24745, 12591273, 51544066569)

def bounds(n):
    w = n.bit_count()
    lam = n.bit_length() - 1
    return lam+(w-1).bit_length(), lam+w-1

def read_csv(stream, bits):
    table = list(csv.reader(stream))
    assert table[0] == HEADER and len(table) == bits+1
    return table[1:]

def verify_table(data, raw):
    for w, row in enumerate(data, 1):
        assert len(row) == 5 and int(row[0]) == w
        for i, j in enumerate((1,3)):
            count = int(row[j+1])
            assert 0 <= count <= math.comb(39,w)
            assert bool(row[j]) == bool(count)
            if count:
                n = int(row[j])
                assert 1 <= n < (1<<39) and n.bit_count() == w
                if raw is not None:
                    raw.seek(n)
                    assert raw.read(1) == bytes((bounds(n)[i],)), (n,i)
        assert bool(row[1]) == (w <= 36)
        assert bool(row[3]) == (w <= 8)
        if w <= 8:
            assert int(row[3]) == FLAMMENKAMP[w-1]
        if w <= 3:
            assert int(row[1]) == int(row[3]) == (1<<w)-1
            assert int(row[2]) == int(row[4]) == math.comb(39,w)
        else:
            assert int(row[2])+int(row[4]) <= math.comb(39,w)
    print('Checked the 39 rows, including the eight published upper firsts.')
    if raw is not None:
        print('Verified all 44 listed endpoints against the raw length bytes.')

def test_scanner(exe, raw, bits=18):
    raw.seek(0)
    lengths = raw.read((1<<bits)+1)
    assert len(lengths) == (1<<bits)+1
    rows = [[str(w),'','0','','0'] for w in range(1,bits+1)]
    excess = bytearray([0])
    for n in range(1,1<<bits):
        lower, upper = bounds(n)
        assert lower <= lengths[n] <= upper
        excess.append(lengths[n]-lower)
        row = rows[n.bit_count()-1]
        for j, value in ((1,lower),(3,upper)):
            if lengths[n] == value:
                row[j] = row[j] or str(n)
                row[j+1] = str(int(row[j+1])+1)
    excess.append(0)
    def check(kind, path):
        text = subprocess.check_output(
            [exe,kind,path,str(bits),'1'],text=True)
        assert read_csv(io.StringIO(text),bits) == rows, kind
    check('ln',raw.name)
    with tempfile.TemporaryDirectory() as tmp:
        for base,kind in enumerate(('4ln','4ln1')):
            tokens = {}
            payload = bytearray()
            for k in range(base,1<<bits,4):
                word = bytes(excess[k:k+4])
                payload.append(tokens.setdefault(word,len(tokens)))
            packed = Path(tmp)/kind
            packed.write_bytes(len(tokens).to_bytes(4,'little')+
                               b''.join(tokens)+payload)
            check(kind,packed)
    print(f'All three decoders agree with the Python scan of 1 <= n < 2^{bits}.')

def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable checks')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--scanner',type=Path)
    p.add_argument('--raw',type=Path)
    args = p.parse_args()
    if args.scanner and not args.raw:
        p.error('--scanner requires --raw')
    with (HERE/'firsts.csv').open(encoding='utf-8-sig',newline='') as f:
        data = read_csv(f,39)
    if args.raw:
        with args.raw.open('rb') as raw:
            verify_table(data,raw)
            if args.scanner:
                test_scanner(args.scanner.resolve(),raw)
    else:
        verify_table(data,None)

if __name__=='__main__':
    main()
