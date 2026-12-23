# Failed approaches and dead ends · 22 December 2026

- `release.lean-lang.org` is refused by this session's network; elan cannot install toolchains. Worked around with the GitHub release archive and `elan toolchain link`.
- en.wikisource.org is refused (HTTP 403 through the proxy); WebFetch on Wikisource page URLs from search results returned url_not_found. The stored Project Gutenberg copy available to WebFetch ends before Section A.
- First `run_elab` checks split arguments across lines and failed to parse; each check now stands on one line.
- A first negative-test checker ran tactics with error recovery and reported "negative test succeeded"; `withoutRecover` and `withoutErrToSorry` fixed it.
- The first Section A bridge used `simp` and overlapping match patterns, which introduced `propext`; rewritten with explicit congruences and non-overlapping auxiliary functions. An early injectivity proof by induction failed; replaced by the retraction.
- A local exit-code check printed the status of a command substitution instead of verify.sh; caught by reading the log, then rerun correctly.
- A commit message on #115 lost a backquoted word to shell substitution; the content is unaffected and was not amended, to avoid rewriting a pushed branch.
