# locus-lib

The Lean 4 library of the locus project:

- `Locus`: locus, a term calculus that resembles a bigraph;
- `Bigraph`: bigraphs, formalised from Jensen and Milner's technical
  report UCAM-CL-TR-580 (2004), cited as [JM04];
- `Problems` (`Bigraph.Problems`): the Lean side of the problems and
  exercises of the bigraph tutorial, with a certificate checker for
  "these two are the same bigraph";
- `BigraphSim`: bigraphs as finite data and a certified simulator;
- `Meta`: axiom audits (`#axioms_within`, `#axiom_sweep`) and `#slime`.

It depends on core Lean only. The toolchain is in `lean-toolchain`.

The bigraph tutorial and its problem books, which this library
accompanies, are at <https://projects.fairflow.co.uk/locus/>.

## References

The comments cite published work by short keys such as [JM04] (TR-580)
and [BiCoq]. The full references are in [`REFERENCES.md`](REFERENCES.md).
No text of the cited works is reproduced here; definitions taken from them
are stated in our own words, with the source's numbering.

## Use

In a Lake package's `lakefile.toml`:

```toml
[[require]]
name = "locus-lib"
git = "https://github.com/fairflow/locus-lib"
rev = "v0.1.0"
```

## Licence

GNU General Public License, version 3 or (at your option) any later
version. See `LICENSE`.
