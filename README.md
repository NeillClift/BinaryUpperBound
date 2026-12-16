# BinaryUpperBound

**When is the binary method shortest?** For every positive number $w$ of binary ones, there is a number $x_w$ for which the answer is yes. The construction also gives one infinite chain whose every prefix is shortest and whose number of small steps tends to infinity.

[Read the proof](PROOF.md) · [Main Lean theorems](BinaryUpperBound.lean) · [First occurrences at both bounds](table/README.md) · [Table data](table/firsts.csv)

## The construction

Start with $x_1=1,\ x_2=3,\ x_3=7,\ x_4=29$. Then append successively longer strings of binary digits ending with a one, using

$$
x_w=2^{3\cdot 2^{w-4}}x_{w-1}+1\qquad(w\ge5).
$$

The first few terms of the resulting addition chain are

$$
1,2,3,6,7,14,28,29,58,116,232,464,928,1856,1857,3714,\ldots
$$

At every $b\ge0$ the ordinary minimum length satisfies

$$
\ell(2^b x_w)=\lfloor\log_2(2^b x_w)\rfloor+w-1.
$$

The minimum allows any two earlier terms, including the same term twice. For $w\ge4$ the example has $3\cdot2^{w-3}-1$ bits. With ten ones it fits in 383 bits and needs exactly [391 additions](weight10.txt).

Walter Hansen proved upper-bound sharpness in his [1957 thesis](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf), §4, Satz 17. The present argument gives smaller explicit witnesses than a direct application of his sufficient spacing condition. The [proof](PROOF.md) distinguishes these examples from the least numbers and explains the connection with [Flammenkamp’s infinite addition chains](https://wwwhomes.uni-bielefeld.de/achim/infinite.html).

## Check the proofs

Use [elan](https://github.com/leanprover/elan) and Git. The toolchain file selects Lean 4.36.0. Run these commands from a fresh checkout.

~~~sh
lake exe cache get
lake build
~~~

Lake pins [Knuth–Stolarsky](https://github.com/NeillClift/knuth-stolarsky/tree/6105e61bb209d718387195177f11185db9c9fabc) and its mathlib dependencies. The upper-bound proof uses the ordinary chain definition, normalization and basic digit arithmetic from that project. It does not invoke the Knuth–Stolarsky inequality. The companion lower-bound result uses that inequality.

| Statement | Location |
|---|---|
| Open interval at every scale | [BUB.intervals](BinaryUpperBound.lean) |
| Binary optimality for each weight and all doublings | [BUB.binary_upper_bound](BinaryUpperBound.lean) |
| Infinite chain with every prefix optimal | [BUB.infinite_binary_chain](BinaryUpperBound.lean) |
| Attainment of the rounded lower bound in every binade with $\lambda\ge2(w-1)$ | [Sharp.sharp_at](Sharpness.lean) |

Each of the four declarations has an axiom report. The expected list is `propext`, `Classical.choice` and `Quot.sound`.

## Calculations

[First occurrences](table/README.md) were obtained by scanning the stored addition-chain lengths below $2^{39}$. The table distinguishes the first example at a weight from a convenient example proved by a formula. The table is a computation separate from the Lean proofs.

For optional arithmetic checks, use Python 3.10 or newer with the standard library.

~~~sh
python check.py
python table/verify.py
~~~

The first script regenerates the size comparison and ten-one chain. The second checks the table. Repeating the full search requires the separate length data described in the [table instructions](table/README.md).

## Credit and license

Neill Clift, with assistance from OpenAI Codex · 16 December 2026.

The code and accompanying notes are licensed under [Apache 2.0](LICENSE). Dependencies keep their respective licenses.
