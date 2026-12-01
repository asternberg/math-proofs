# A composite term in OEIS A351627

**Computational evidence · Assaf Sternberg, with Codex · November 30, 2026**

**The tabulated value of A351627(1374) is composite.** It is a 259-digit quotient divisible by both 47 and 227. Its complete factorization has 66 prime factors, each with exponent one. This contradicts the conjecture in the OEIS entry if the underlying highly composite number tables are correct. The stock checker subsequently accepted a [Lean disproof of universal primality](../../proofs/oeis-a351627.lean). The particular index below comes from the two table scans. [Conjecture and definition of A351627](https://oeis.org/A351627) · [Exact quotient and factorization](witness.json)

## How to locate the term

A highly composite number has more positive divisors than every smaller positive integer. A133411 starts at 1. Each new term is the least larger highly composite multiple of the preceding term. A351627(n) is the ratio A133411(n+1)/A133411(n), with indices starting at 1. [A133411](https://oeis.org/A133411) · [Highly composite numbers, A002182](https://oeis.org/A002182)

Scan the highly composite numbers in ascending order, retaining a record exactly when the previous retained record divides it. Every factorization is supplied in prime order starting at 2. Divisibility is therefore a componentwise comparison of exponents, with missing exponents treated as zero. The first composite quotient uses the following two retained records.

| A133411 index | Highly composite record | Ordered prime exponents, in runs |
|---:|---:|---|
| 1,374 | 170,873 | 19, 12, 8, 6, 5, four repeated 3 times, three repeated 6 times, two repeated 34 times, one repeated 1,225 times |
| 1,375 | 181,308 | 19, 12, 8, 6, 5, four repeated 3 times, three repeated 7 times, two repeated 36 times, one repeated 1,284 times |

No intervening record in the table is divisible by record 170,873. Subtracting the two exponent vectors gives 66 entries equal to one and all other entries zero. For example, the exponent of the 15th prime, 47, increases from 2 to 3. The scan also finds that each of the preceding 1,373 quotients adds just one prime factor.

## Reproduce the computation

Both programs use Achim Flammenkamp’s published tables. The Python calculation uses the 779,674-record table. The C++ cross-check uses the separately encoded 100,181,452-record table and compares the counts of primes at or above each exponent. The two programs agreed on the index, both record numbers and both exponent vectors. They share Flammenkamp’s tabulation as their mathematical input. The first 223 retained terms were also checked against Antti Karttunen’s OEIS b-file for A133411. [Flammenkamp’s tables and format descriptions](https://wwwhomes.uni-bielefeld.de/achim/HCN/) · [A133411 reference prefix](https://oeis.org/A133411/b133411.txt)

Download the smaller table and run the Python 3 checker in this directory. It checks the compressed file’s SHA-256 and recomputes the complete JSON witness using integer arithmetic.

```sh
curl -fLO https://wwwhomes.uni-bielefeld.de/achim/HCN/HCN.bz2
python3 verify.py HCN.bz2 > reproduced.json
diff -u witness.json reproduced.json
```

To check the 223-term prefix as well, pass the downloaded OEIS b-file with `--prefix b133411.txt`. For the independent C++17 cross-check, download the larger table, verify its SHA-256 against the value below and stream its first 181,308 records using Python’s standard library.

```sh
curl -fLO https://wwwhomes.uni-bielefeld.de/achim/HCN/HCN_100181452_expo_short.xz
c++ -std=c++17 -O2 crosscheck.cpp -o crosscheck
python3 -c 'import itertools, lzma, sys; sys.stdout.buffer.writelines(itertools.islice(lzma.open(sys.argv[1]), 181308))' \
  HCN_100181452_expo_short.xz | ./crosscheck
```

| Compressed input | SHA-256 |
|---|---|
| `HCN.bz2` | `01c55f22139da8b16cfe4b91eafa6c7110bec501c8d5c318ba135e48b5a17fa6` |
| `HCN_100181452_expo_short.xz` | `c2a5538b3438a5447c0644cbcf807451c87f323dd03d186acc0d29dace5fa27d` |
