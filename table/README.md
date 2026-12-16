# First occurrences at the two bounds

For a positive integer $n$ let $w$ be its number of binary ones, $\lambda(n)=\lfloor\log_2 n\rfloor$ and $s(n)=\ell(n)-\lambda(n)$, where $\ell$ is ordinary addition-chain length.

[The CSV](firsts.csv) reports a scan of **every positive integer below $2^{39}$**, including even integers. In each row the first and count refer to integers, with each integer counted once regardless of how many shortest chains reach it.

| Columns | Condition |
|---|---|
| `first_lower`, `lower_count` | $s(n)=\lceil\log_2 w\rceil$ |
| `first_upper`, `upper_count` | $s(n)=w-1$ |

A nonempty first value is the global minimum at that weight because all smaller positive integers were tested. A blank value and a count of zero mean the minimum lies beyond the search range. The counts themselves always refer to the finite range. For weights 1, 2 and 3 the two conditions coincide.

There are lower-bound firsts for weights 1 through 36 and upper-bound firsts for weights 1 through 8. At weight seven they are 319 and 12,591,273. At weight eight exactly 211 entries attain the upper bound, starting at 51,544,066,569. The upper firsts agree with [Achim Flammenkamp's published list](https://wwwhomes.uni-bielefeld.de/achim/addition_chain.html), accessed 16 December 2026. See also [the lower-bound construction](https://www.additionchains.com/KnuthStolarsky.html#sharpness) and [the upper-bound proof](../PROOF.md).

Every nonempty binary prefix of an upper-bound example must attain the upper bound, since a saving on a prefix could be carried through the rest of the binary method. The first example at a given weight must therefore be odd. Otherwise deleting its last binary zero would give a smaller example of the same weight. If the first weight-nine example $n$ lies in $[2^{39},2^{40})$, then $(n-1)/2$ must be a weight-eight hit in $[2^{38},2^{39})$. Repeating the scan with a bit limit of 38 finds 82 weight-eight hits below $2^{38}$. This leaves just $211-82=129$ candidates in the next interval for the first weight-nine example. The CSV makes no claim about which, if any, succeed.

## Reproducing the calculation

[The scanner](firsts.cpp) uses C++20. Run from this directory with a 64-bit compiler. The large length files are external data. The scan assumes these lengths are exact and does not rerun the underlying shortest-chain searches. The proofs of existence for every weight do not depend on the files.

In a Visual Studio developer command prompt, for Neill Clift's zero-based table, run

```bat
cl /nologo /O2 /EHsc /std:c++20 /arch:AVX2 firsts.cpp
firsts.exe 4ln add39z.4ln 39 16 > result.csv
```

On a Unix-like system, an equivalent build and run with the public one-based format is

```sh
c++ -O3 -std=c++20 -pthread -march=native firsts.cpp -o firsts
./firsts 4ln1 add39.4ln 39 16 > result.csv
```

The arguments specify the format, file path, bit limit (2 to 39), and number of reader threads (1 to 64). Set the bit limit to 20 for a quick test with a suitable file. The scanner checks $1\le n<2^{\text{bits}}$. It writes progress on standard error and the CSV on standard output. It reads blocks independently and combines the minima and counts across threads.

* `ln` reads the raw file `add39z.ln`. Byte $n$ contains $\ell(n)$.
* `4ln` reads `add39z.4ln`. A four-byte little-endian integer gives the number of four-byte dictionary entries. Each subsequent byte selects one dictionary entry. At payload index $k$ the entry gives the four excesses $s(n)-\lceil\log_2 w\rceil$ for $n=4k,4k+1,4k+2,4k+3$ in that order. The scanner ignores slot 0. It uses only the first $2^{37}$ payload bytes from the local 39-bit file.
* `4ln1` uses the same dictionary layout, with the first entry covering 1 through 4. This matches the offset $D=1$ in [Flammenkamp's decoder](https://wwwhomes.uni-bielefeld.de/achim/ddt4ln.c) for the older [public data files](https://wwwhomes.uni-bielefeld.de/achim/addition_chain.html). Decompress the file first. The scanner omits the final power-of-two slot for this format. This reader was tested on a synthetic one-based encoding of the raw table prefix. The full published archive has not been downloaded or scanned here.

The full local packed file had 161 dictionary entries. Its entire 39-bit prefix gave the same output on two runs. Scanning all 549,755,813,887 positive inputs again from the raw length bytes gave identical first occurrences and counts in every row. Both formats come from the same length data, so this cross-check tests decoding and indexing while still relying on the original length calculations.

## Additional checks

With Python 3.10 or later, `python verify.py` checks the structure of the CSV, the binary weights, counts for weights through three, and the eight published upper firsts. To check the length byte for every listed endpoint and compare all scanner modes against an independent Python calculation through 18 bits, run

```sh
python verify.py --scanner ./firsts --raw add39z.ln
```

On Windows, use `firsts.exe` as the scanner path. The independent small scan also generates both compressed input layouts, including the one-based test above.
