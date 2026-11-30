"""Find the first composite A351627 quotient in Flammenkamp's explicit HCN table."""
import argparse
import bz2
import hashlib
import json
from itertools import islice, zip_longest
from math import isqrt, prod
from pathlib import Path

TABLE_SHA256 = "01c55f22139da8b16cfe4b91eafa6c7110bec501c8d5c318ba135e48b5a17fa6"


def decode(line):
    fields = line.split()
    width = int(fields[0])
    runs = []
    for field in fields[1:]:
        exponent, separator, count = field.partition(b"^")
        run = (int(exponent), int(count) if separator else 1)
        if min(run) < 1 or (runs and run[0] >= runs[-1][0]):
            raise ValueError(f"Invalid factorization: {line!r}")
        runs.append(run)
    if sum(count for _, count in runs) != width:
        raise ValueError(f"Invalid prime count: {line!r}")
    return runs


def divides(left, right):
    """Compare exponents at corresponding primes without expanding long runs."""
    i = j = left_used = right_used = 0
    while i < len(left) and j < len(right):
        if left[i][0] > right[j][0]:
            return False
        used = min(left[i][1] - left_used, right[j][1] - right_used)
        left_used += used
        right_used += used
        if left_used == left[i][1]:
            i += 1
            left_used = 0
        if right_used == right[j][1]:
            j += 1
            right_used = 0
    return i == len(left)


def exponents(runs):
    return [e for e, count in runs for _ in range(count)]


def primes():
    found = []
    candidate = 2
    while True:
        bound = isqrt(candidate)
        if all(candidate % p for p in found if p <= bound):
            yield candidate
            found.append(candidate)
        candidate = 3 if candidate == 2 else candidate + 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="Flammenkamp's HCN.bz2")
    parser.add_argument("--prefix", type=Path, help="Optional OEIS A133411 b-file")
    args = parser.parse_args()
    if hashlib.sha256(args.table.read_bytes()).hexdigest() != TABLE_SHA256:
        raise ValueError("Table SHA-256 differs from the published input")
    prefix = {}
    if args.prefix:
        for line in args.prefix.read_text().splitlines():
            parts = line.split()
            if parts and parts[0].isdigit():
                prefix[int(parts[0])] = int(parts[1])

    previous = []
    previous_record = term = 1
    with bz2.open(args.table, "rb") as records:
        if decode(next(records)) or prefix.get(1, 1) != 1:
            raise ValueError("A133411 must start at 1")
        for record, line in enumerate(records, start=2):
            current = decode(line)
            if not divides(previous, current):
                continue
            if term + 1 in prefix:
                value = prod(p ** e for p, e in zip(primes(), exponents(current)))
                if value != prefix[term + 1]:
                    raise ValueError(f"OEIS prefix mismatch at term {term + 1}")
            added = sum(e * k for e, k in current) - sum(e * k for e, k in previous)
            if added != 1:
                old, new = exponents(previous), exponents(current)
                prime_list = list(islice(primes(), len(new)))
                factors = [(p, b - a) for p, (a, b) in zip(
                    prime_list, zip_longest(old, new, fillvalue=0)
                ) if b != a]
                quotient = prod(p ** e for p, e in factors)
                if added < 2 or sum(e for _, e in factors) != added:
                    raise ValueError("The selected records do not yield a composite quotient")
                witness = {
                    "sequence_index_one_based": term,
                    "previous_hcn_record_one_based": previous_record,
                    "next_hcn_record_one_based": record,
                    "previous_runs": previous,
                    "next_runs": current,
                    "prime_factor_count_with_multiplicity": added,
                    "quotient_prime_factorization": factors,
                    "quotient": str(quotient),
                }
                print(json.dumps(witness, indent=2))
                return
            previous, previous_record = current, record
            term += 1
    raise ValueError("Reached the end of the table without a composite quotient")


if __name__ == "__main__":
    main()
