# Rewrite plan: the restricted framework and its theories

Written 2026-11-27. This file replaces `chapters-3-4-plan.md`, which describes an abandoned design
(theories as pairs (Ξ, 𝒜), generated judgement forms, standard and Henkin models, positivity as a
property of signatures).

**Status of the mathematics.** The definitions and statements below are the ones agreed in
discussion. None of the new proofs has been written out. Every statement carries one of three
marks, and §7 collects the obligations.

- **[adapts]**: the proof in the current text carries over with the changes named.
- **[sketch]**: there is a proof idea, checked at the level of an outline, and no written proof.
- **[cited]**: a result of Uemura's thesis, used as stated there.

References to Uemura are to the thesis, *Abstract and concrete type theories* (2021).

---

## 1. The design in one page

The framework keeps Uemura's three levels: the slots of a signature, the metavariables of an
environment, and the variables of a context. It differs from his framework in one respect.

> The type of a variable may be any *variable type* `[Δ]K`, where `Δ` is a context and `K` a sort
> in `type`. In his framework `Δ` is empty.

The rest follows his design.

- There are two universes, `type` ⊆ `Type`. A sort slot is declared in one of them. The sorts in
  `type` are the representable ones: only variables of such sorts, and of variable types built from
  them, can be bound.
- There are no sort variables: a hypothesis never concludes with a universe.
- There are no equations between sorts, only between elements of a sort.

Consequences, which are the content of Chapters 3 and 4:

1. Every signature is a theory. There is no positive or non-positive distinction to draw inside
   the framework.
2. Every theory Σ has a syntactic category with representable maps (CwR) `Cl(Σ)`, so Uemura's
   notions of model and morphism of models apply, and the syntax of Σ is the initial model.
3. The semantic counterpart of the one change is a closure property: the representable maps of
   `Cl(Σ)` are closed under pushforward along representable maps. Uemura does not require this of a
   CwR (his Rem. 3.2.11), and a SOGAT presents a CwR without it.
4. Nothing semantically new arises: every theory is equivalent to a SOGAT, and for a SOGAT our
   semantics is a conservative extension of his, by richer contexts.

Models of the framework itself are not a notion of model of a theory. They appear once, as the
technical tool of Chapter 3 that replaces the partial interpretation of raw syntax which Uemura
carries out by hand (his §4.8.2).

---

## 2. Decisions

### 2.1 In force

| Decision | Source |
|---|---|
| Good semantics means Uemura's: models of a CwR, his morphisms, initial syntax | 2026-11-26 |
| Second universe `type` ⊆ `Type`; representability is determined by the universes | 2026-11-26 |
| The framework is restricted so that all its theories are good | 2026-11-26 |
| The rules carry no external index; contexts and environments are derived forms | 2026-11-27 |
| The contexts of a theory are all telescopes of variable types (one framework, no tower) | 2026-11-27 |
| No models of the framework as a notion of model; no conjectures | 2026-11-26 |
| The Lean development is out of scope | 2026-11-26 |
| The framework keeps the name `ToS^ω` (was D1) | 2026-11-27 |
| Π-TyEq carries the premises that both telescopes are environments (was D2) | 2026-11-27 |
| After every step the rest of the text is checked and made consistent with the change | 2026-11-27 |
| In a model, variable and metavariable types are separate sorts of types, not predicates (was D4) | 2026-11-27 |
| Variables do not stand for equations: no equational entries in variable contexts, "for now" | 2026-11-28 |
| No proposition symbols: equations only; a (representable) proposition is presented as a sort in `Type` (`type`) with the equation `p = q` (was D7; proposed 2026-11-29, the user answered "Cool.") | 2026-11-29 |
| Step D contains only the head form of generation ("Let's do just the head form. But find a nice way to phrase it."); the full form is added only if Chapter 4 needs it (was D3) | 2026-11-29 |

### 2.2 Open, to be settled at the step where each matters

| # | Decision | Needed at | Default if nothing is said |
|---|---|---|---|
| D5 | Name for a CwR whose representable maps are closed under pushforward | step F1 | "Π-closed" |
| D6 | Name of the class of theories | step F2 | "theory of order n" |
| D8 | Infinite signatures, needed only for the countable form of Theorem 3 | step F6 | chains of finite signatures |
| D9 | Adequacy against SOGATs as a theorem (§6.5) | step F5 | a remark, unless the proof is short |
| D10 | A no-go theorem, or the section "limits of the framework" (§6.7) | step F7 | the section |

Settled on 2026-11-30 (the user's words in quotes), for the first step of Chapter 4:

- D6: "let's go with HOGATs for now" (higher-order generalised algebraic theories).
- D5: "Π-closed CwR is fine".
- Signatures are written with named slots and "leave out arguments that can be inferred"; the
  convention has to be stated once.
- The definition of order by the ranks of bound variables was called "totally weird"; replaced
  by: the rank of an entry `[Θ]C` is 0 if Θ is empty and otherwise one more than the largest rank
  of an entry of Θ (the rank of its arity, Chapter 1); the rank of Σ is the maximum over its
  entries; "of order n" means rank at most n. This is the usual order of the type of an
  operation, so order 1 = GAT and order 2 = SOGAT; n-th order logic has order n + 1.
- Examples: "remove untyped lambda-calculus example, try to come up with more interesting
  examples of order ≥ 3"; "Sketch non-examples, too."
- "proofs of A and B in full. no referee, but double-check yourself that everything is in
  order" (A: `Cl(Σ)` is a small CwR; B: it is Π-closed). My reading: full proofs in the text.
- Plan of the step, as restated to the user: §4.1 HOGATs, rank, examples and non-examples;
  §4.2 recollection of CwRs (cited); §4.3 `Cl(Σ)`, Propositions A and B, models of a HOGAT as
  models of the type theory `Cl(Σ)`, the initial model (cited). The concrete description of the
  models of the examples waits for the universal property (old Theorem 1), the step after.

---

## 3. Order of work

Each step is one request or a few. Before a step starts, the decisions listed for it are asked.
Every edit is compiled in a scratch copy first.

**Step A. Cut. Done on 2026-11-27.** On the user's instruction ("cut everything now, including
chapters 3 and 4") the following was removed; all of it is in git at commit `6697c98`, whose line
numbers are used below.

- `chapters/well-formed-syntax.tex`: §2.4.2 "Rules" and §2.4.3 "Admissible rules", lines
  997–1124. Definition 2.71 is `def:tos`, at line 1035; the cut starts 38 lines earlier because
  the prose and the figure of §2.4.2 stand before the definition in the source. §2.4.1 "Raw
  syntax" (lines 801–995) stays.
- `chapters/initiality.tex`: everything after the heading, the label and the block of local
  macros (lines 16–740).
- `chapters/theories.tex`: everything after the heading, the label and the block of local macros
  (lines 19–540).

The dissertation builds; the one dangling reference is `fig:tos`, in the introduction of §2.4
(line 799), which the figure of step C will resolve. To read old text:
`git show 6697c98:dissertation/chapters/<file>.tex`.

**Step B. Raw syntax. Done on 2026-11-27.** Edits in §2.4.1: the conclusions in
`def:hypothetical` (two universes, equations at a sort expression, "sort expressions" for the
former "type expressions"), the sentence on the forms of judgement after it, the action in
`def:entry-action`, and the equation in `prop:tos-raw`(4) (§4.1 below). Consistency pass, on the
user's instruction: `def:tnm` in §2.1 now declares the sorts of the theory of natural models in
`Type` (a generalised algebraic theory has no representable sorts; Uemura §4.6.5, Ex. 4.6.29), and
"families of types", "element of a type" became "families of sorts", "element of a sort" in the
introduction of §2.4 and before `def:kinds`. Still to adjust at step C, when the rules exclude
it: the sentence after `def:hypothetical` saying that hypotheses "may be families and equations
as well as elements".

**Step C. Rules. Done on 2026-11-27** ("Good! Write step C."). New §2.4.2 at the end of
`chapters/well-formed-syntax.tex` (lines 998–1083): opening paragraph; roles (assumed against
bound, Uemura cited); `def:ctx-env` (the two derived forms, five rules read as equivalences);
`ex:ctx-env` (quantifiers over `i : type` and `o`); the figure `fig:tos`; three paragraphs on the
rules; `rem:uemura-rules`; `def:tos`. Local macros `\isctx`, `\isenv`. Consistency edits made
with it: the sentence after `def:hypothetical` lost "families and"; the chapter introduction and
the introduction of §2.4 say "kinded expressions". Three references wait for step D:
`prop:inversion`, `fig:tos-admissible` (twice) and `sec:tos-admissible`. The last one is cited in
`ex:ctx-env` for the claim that `o : type` is not derivable when `o` is declared in `Type`, so
step D must contain the generation statement P3.

Found in the consistency pass and left for the user to decide: the introduction of Chapter 1
(`raw-syntax.tex`, lines 4–32).

1. *Π-formation with metavariables that stand for types* (`A : [] type`, `B : [x : A] type`,
   `Π : [A : type, B : [x : A] type] type`, and `B : [x : ℕ] type` at line 32). Before the
   redesign these were well-formed entries. Now a hypothesis `A : type` assumes a sort. DONE on
   2026-11-28 ("make the change in the Pi-formation rule, replacing type with ty"): the rule
   stays in traditional notation and is recorded with two judgement forms as sorts, `ty` and
   `tm(A)`: `A : [] ty`, `B : [x : tm(A)] ty`, `Π : [A : ty, B : [x : tm(A)] ty] ty`,
   `x : [] tm(ℕ)`, `B : [x : tm(ℕ)] ty` (lines 4, 9, 11–12, 15, 32). Arities and ranks are
   unchanged.
2. *Rank 3 by abstraction over a Π-like operator* (`eqPreserve`). Corrected reading (2026-11-28;
   my first report overstated it): the example stays valid as an expression over a signature that
   contains `F` as a slot; that slot is well formed, and the arity of the context has rank 3. It
   is the type of a *slot with `F` among its premises* only if `ty : type`, that is, in a theory
   whose types can be bound as variables. `ty : type` is a choice of the object theory, not
   excluded: System F makes it; Martin-Löf type theory as usually presented does not (its
   contexts hold term variables only, and Uemura declares `U` in `Type`). DONE on 2026-11-28
   ("replace eqPreserve with eliminator for W-types"): lines 18–30 of `raw-syntax.tex` now say
   that rank 3 and higher arise when the variables bound by a rule bind variables themselves,
   with the induction step of the eliminator of W-types (the subtrees `f : [y : tm(B(a))] tm(W)`
   and the induction hypotheses `h` are variables of rank 1, the premise `d` has rank 2, the
   eliminator rank 3; footnote citing Uemura, Rem. 3.2.12), and the quantifiers of higher-order
   logic for the higher ranks. The only `\texttt{type}` left in Chapter 1 is in the traditional
   display of the Π-formation rule, by design.

*Variables and equations* (the user asked on 2026-11-28 why a variable cannot stand for an
equation). It is a choice, as in Uemura: his built-in equality is a proposition of class `Prop`
(Def. 4.2.10, `eq(K, a₁, a₂)`), and a hypothesis of a context must be of class `prop` (Def.
4.3.3), which a theory opts into by declaring a symbol, as cubical type theory does for
cofibrations (Rem. 4.2.7). Allowing equations in variable contexts would break nothing in the
syntax; it would make every equaliser projection representable, so a model would need contexts
restricted by equations, and the same conservativity argument would be needed for them. A theory
that wants this can declare a representable identity sort with reflection.

Motivation to give in the text (asked again on 2026-11-29; all references checked in the thesis).
Uemura makes the same choice: an environment may assume any proposition, equations included,
under a context (Def. 4.3.4), which is our `[Δ](l =_B r)`; a context may only contain hypotheses
of class `prop` (Def. 4.3.3), and there is a coercion from `prop` to `Prop` but none back. He
does not discuss the alternative; his principle is in §3.2: a family of judgement forms is a
representable map "when contexts in the type theory can be extended by those judgment forms",
and equality judgement forms are built from finite limits. The argument for the choice: opting
in is possible and opting out would not be. `Eq : [Θ, a : A, b : A] type` with `refl`, reflection
and uniqueness of proofs makes the diagonal of `A` representable, so `p : Eq(l, r)` is a variable
that amounts to the hypothesis `l = r`; extensional identity types do this, and cubical type
theory does it for the equations with an endpoint (§4.6.3). With equations as variables by
default, every model of every theory would need contexts restricted by equations.

Also: Chapter 1 writes "meta-variable", Chapter 2 "metavariable".

**Step D. Admissible rules. Done on 2026-11-29** ("Go.", with the decisions: wording of the
head form yes; facts for later stated now; the pending edits of §2.4.2 ok; one sentence on
equations now; lifting verbatim). New §2.4.3 at the end of `chapters/well-formed-syntax.tex`
(lines 1085–1217), compiled in a scratch copy first (0 errors, no overfull boxes, no undefined
references, 67 pages). Contents and numbers in the build:

- Lemma 2.75 `lem:lifting` (Lifting): statement and proof restored from the commit, with the
  title added and `Kl(𝔼)` in the proof changed to the monad of kinded expressions.
- Lemma 2.76 `lem:ctx-env` (new): ctx ⟹ env ⟹ `⊢ Γ.Θ`; stability under substitution;
  concatenation. The domain of the substitution is written Ξ there.
- Proposition 2.77 `prop:inversion`: restated with the environment in (1), the environments and
  the forms of equal conclusions in (2), and the sentence that the universes are never equal;
  proof adapted as recorded in §4.5.
- Corollary 2.78 `cor:entries` (new): the well-formed entries, and with it the well-formed
  contexts.
- Figure 2.4 `fig:tos-admissible`, Proposition 2.79 `prop:tos-admissible`: restored; Hyp at a
  sort expression `B`, Conv-Elem with the premise at `Type`; the upward Π-Tm in the proof takes
  its environment premise from inversion.
- Remark 2.80 `rem:app`: restored, one clause added on the environment premise.
- Proposition 2.81 `prop:sorts-of-type` (new; since 2026-12-01 Corollary 2.82 of `prop:generation`): "A sort of `type` is declared in `type`: if
  `Γ ⊢ S(t) : type`, then `S : [Θ]type ∈ Γ`", proved by minimality (the head of `S(t)[σ]` is the
  head of `σ(S)`), followed by the gloss "a sort whose head is declared in `Type` is not a sort
  of `type`, whatever its arguments, and Incl-Tm has no converse" and the consequence for
  variable contexts. The full generation statement (P3) is not in the text.

Changes of 2026-11-29 after the user read the section ("Do it."): (1) inversion is stated with
inference rules, the seven rules read upwards with all judgements below a line as conclusions,
in three parts (well-formedness of types, equality of types, equality of terms), and the clause
on the forms of equal conclusions is replaced by "the judgement `Γ ⊢ Type ≡ type` is not
derivable, in any context Γ" (the clause had no other content: conclusions of different forms
have different shapes and are not comparable); the proof reads this off the definition of
invertibly equal entries, and the Conv-TmEq case of `prop:sorts-of-type` cites it; (2) the
convention sentence of `def:hypothetical` now also fixes `B, B′` for sort expressions; (3)
`lem:lifting` moved, statement and proof unchanged, to the end of §2.4.1 after the notation
blocks, introduced by "Finally, we record how…"; §2.4.3 now opens with `lem:ctx-env`. Numbers
now: Lemma 2.71 lifting, Definition 2.72 `def:ctx-env`, Example 2.73 `ex:ctx-env`, Remark 2.74
`rem:uemura-rules`, Definition 2.75 `def:tos`; 2.76–2.81 as above. Explained to the user: `≡`
between types is a judgement form of every typing and `Type ≡ type` is a raw judgement (same
shape), whereas what was removed are conclusions equating sorts; `c` ranges over non-equational
conclusions and `C` over all (stated in `def:hypothetical`); `prop:sorts-of-type` carries the
two non-derivability claims (`ex:ctx-env`(2), no converse of the inclusion rules).

Verification (the user: "Verify the proofs and correct them if needed", 2026-11-29). My own
recheck found no error. An independent referee pass over lifting, `cor:entries`,
`prop:tos-admissible`, `rem:app` and `prop:sorts-of-type` found no error either (it confirmed
the Subst-Tm case against `def:action`, and that the rules treated in the proof of
`prop:sorts-of-type` are exactly those that can conclude at `[Θ]type`) and ten points of
justification or wording. Corrected in the text: the lifts are cited from
`def:telescope-operations`(2) and called lifts; `x : A ∈ Γ` says that `x` is the slot the entry
declares; Id added where the projection may be the identity; Inst-Eq uses Cong-Tm along an
equality of substitutions; in `rem:app`, "the argument of x at that slot" for "the i-th
argument", Id for the components at the entries of Γ, and "App applies a slot only to arguments
that satisfy its equational premises" for "a slot can only be applied to…" (the old wording read
as the generation statement, which is not proved); the statement of `prop:sorts-of-type` writes
Ψ for the telescope of `S`; the paragraph after it justifies its two consequences (`o` of
`ex:ctx-env` for the failure of the converse of Incl-Tm; the argument for variable contexts).
Left as it is: the proof of lifting, verbatim at the user's wish (the referee listed routine
steps it does not spell out); the letter `S` for a sort slot although `S` is also the set of
shapes in `J_S`. Reported to the user, not edited, in their own text: line 127 stray words; line
914 the codomain of `p_{(Θ,A)}`; line 528 `Ty(Γ) = M(Γ↓)` without `⊔ E`; `J_S`, `Set^S` and `𝔸`
where the kinded versions are meant (lines 825, 855–862); garbled sentences at lines 795 and 894;
typos at lines 982–990; `def:derived-forms` does not say that a form fails where no rule applies.
The second referee pass, over `lem:ctx-env` and the proof of inversion, also found no error: it
re-derived the closure of the invertible judgements under all rules of the two figures. Its
points, all corrected: the induction schemes of `lem:ctx-env` are stated (the first implication
before the second; structural induction for all Γ, Ξ, σ); part (2) declares σ; in the proof of
inversion, "invertibly equal over Γ … and one of the following holds" fixes the scope of the
case distinction, the equality of lifts cites `lem:lifting`(2) with Refl-Ctx, conversion between
`B` and `B′` cites Elem-TyEq and Sym-Ty, a sentence opening the paragraph on conclusions says
what "the conditions are the premises" leaves implicit, and "the condition on the premise
`Γ ⊢ l : B` is the invertibility of `Γ.B`" replaces "the context of the premise"; rule (3) of
the statement now also concludes `Γ ⊢ Θ env`, so that it is the full converse of Π-TmEq. Left:
Δ is the domain of a substitution in the proof of inversion, as in the figure of generic rules,
and the hypotheses of an entry in `def:ctx-env`.

Edits of §2.4.2 made with the step: "goes beyond it" for "departs from it"; one sentence after
the paragraph that follows `def:ctx-env`, on equations being assumed but not bound (Uemura, Defs.
4.2.10 and 4.3.3); `ex:ctx-env` and the sentence on the inclusion rules cite
`prop:sorts-of-type`; `rem:uemura-rules` now lists three further differences (proposition
symbols, Def. 4.2.5, presented here as sorts with at most one element; the theory as a parameter;
infinitely many symbols, Def. 4.5.10). No example was added: on the user's hint `ex:ctx-env`
suffices for Chapter 2, and the W-eliminator and the logic of order n open Chapter 4.

**Step E. Chapter 3.** Restored from the commit section by section, each with the changes of
§5.3: the definition of a model, the theory of models, the syntax as a model, minimality, the
interpretation, the theorem.

*Done 2026-11-29* (the user: "Looks good. If you're confident the plan will work, start the
write-up."; later "Make sure you finish before I run out of fable tokens", so the chapter was
written before the second referee had reported). `chapters/initiality.tex` is the new Chapter 3
(719 lines, 23 pages; scratch build 0 errors, 0 overfull, 0 undefined). The full version with all
proofs is `notes/initiality-full.tex` (not built, 28 pages).

- *Contents.* §3.1 Models: `def:model` (option A of §5.1), unpacking paragraph, `rem:model-precedents`
  (Kaposi–Xie Defs. 14, 15 and Problem 17, checked in the text), `def:ttos`, `lem:tos-models`,
  `lem:mod-limits`, `def:sub-model`, `lem:equaliser`. §3.2: `prop:syn-model` (one proposition with
  the table operation / raw syntax / rules), `prop:minimality`, `cor:uniqueness`. §3.3: strategy
  paragraph; `def:boundary`, `def:type-telescopes`, `eq:iterated-stability`, `def:iterated-pairing`,
  `lem:iterated-pairing`, `def:generic-term`, `def:semantic-telescopes`, `def:semantic-operations`,
  `def:environment-model`, `lem:environment-model`; `def:environment`,
  `def:environment-operations`, `eq:extension-reindexing`; `def:interpretation`,
  `eq:universe-coercion`, `def:substitution-environment`, `def:interpretation-entries`,
  `def:interpretation-contexts`, `def:interpretable`, `prop:interpretation-morphism`;
  `lem:interpretation-substitution` (three parts: reindexing, variables, substitution; only the
  hereditary case is written out). §3.4: `prop:typing-relation`, `thm:initiality`.
- *Labels that exist only in the full version:* `lem:raw-structure`, `lem:rules-closure` (merged
  into `prop:syn-model`), `lem:semantic-telescopes`, `lem:environment-operations`,
  `lem:interpretation-reindexing`, `lem:eta-interpretation`, `cor:interpretation-natural`. The old
  Chapter 4 cites `lem:raw-structure` once: cite `prop:syn-model` in step F.
- *Deviations from §5.1, all forced while writing.* (a) `lem:mod-limits` is stated for the
  forgetful functor to `NM` (complete, faithful, preserves limits; a type of a limit is a variable
  type iff all its components are), not as creation of limits over `Set^6`, which fails for the
  trivial reason that a set of variable types is a subset of the types. (b) `def:sub-model` names
  the implicit arguments of the operations (referee A: with closure under `app` at every
  decomposition `Π(A, C)` of a type, `lem:equaliser` is false; counterexample over `B_0({e, b})`).
  (c) In the proof of minimality, `Ty_ℋ(Γ)` is defined for every well-formed Γ by structural
  recursion on entries, and ℋ by recursion on the length. (d) The unpacking paragraph says that
  `Id`, `refl`, `lam`, `app` have implicit arguments that the types do not determine, and that
  none of `i`, `El`, `Π`, `Id` is assumed injective.
- *Verification.* Own rereading of the full version against Chapters 1–2; referee A on §3.1–3.2:
  no error, every statement verified against non-injective models, rule table for minimality all
  OK, findings applied. Referee B on §3.3–3.4 (interrupted by a crash, resumed; report arrived
  after the first write): no false statement; every definition and proof reconstructed, and
  Defs. 3.13–3.29 implemented in finite models (one with `U_v = U_m` and `i`, `El` not injective)
  with randomized tests of the reindexing, variable and substitution lemmas and of naturality, no
  counterexample; rule table for soundness all OK. Its corrections were applied in a second write
  of the chapter the same day: semantic telescopes are generated inductively, with `(_)°` and the
  two levels by recursion on them; concatenation commutes with reindexing; "irrelevance" (an
  equational entry has at most one term) stated once; in the hereditary case definedness is
  established before the induction hypothesis is used; items (i)–(v) of
  `prop:interpretation-morphism` typeset in roman; the last claim of `prop:typing-relation` is an
  implication only (converse fails: `U_v = U_m`, `i = id`, `Γ = (o : Type)`). Not adopted, for
  the user to decide: writing semantic entries `[τ]𝔟` instead of `(τ, 𝔟)`, which clashes with
  `(τ, 𝔢)` for telescopes.
- *`def:model`(1), reworded the same day on the user's remark* ("be less verbose. don't draw the
  Ty_m -> Ty in the diagram … two decodings El_v and El_m so that the square commutes?"): the
  item now gives decodings `El` of both universes with the commuting square `[U_v] → [U_m]` over
  `Ty_v ⊆ Ty_m`; `P_m`, `P_v` are introduced in item (2).
- *Old text touched while restoring* (reported to the user): in `def:iterated-pairing` the
  unfinished renaming `h → g` was completed in four formulas (`ugh]`, `(h^{+Φ})^{+A}`, `u[h]`,
  `a[h]`); `[A] ≅ yo(pt.A)` instead of `=`; the wording of "a global element"; the first item of
  `def:semantic-operations` reworded ("we than have that").
- *§3.3 reduced to a sketch, same day, on the user's request* ("Section 3.3. - Interpretation is
  waaaaay too long. I'd really like just a high-level conceptual sketch of the construction of a
  map out of the syntax. Max 3 pages long. Rework. The rewrite should also apply to proposition
  3.29. Store the full proof somewhere, if needed later."; Proposition 3.29 was
  `prop:typing-relation`). The chapter is now 308 lines, 11 pages; §3.3 is 2.9 pages of prose
  (semantic entries, environment model, environments, the interpretation, universes read off the
  head) with one proposition `prop:interpretation-morphism` (ℐ ⊇ 𝒲, `⟦_⟧ : 𝒲 → Env(𝒟)` preserves
  the operations, the two levels and judgemental equality) and a "sketch of proof"; §3.4 is the
  theorem with a short proof from it. All other labels of §3.3–3.4 exist only in
  `notes/initiality-full.tex`, which is the stored full proof. **Consequence for step F:**
  `def:type-telescopes`, `def:iterated-pairing`, `lem:iterated-pairing`, `def:generic-term`,
  `eq:iterated-stability`, which the old Chapter 4 cites, are no longer in Chapter 3; restore
  them from the notes file where Chapter 4 uses them (or in §2.1), after asking the user.
- *Sub-models are subobjects (2026-11-30, the user: "I want to make 'sub-model' mean subobject
  and strengthen minimality to all subobjects").* `def:sub-model`: a subobject of 𝒟 in
  `Mod(ToS^ω)`, i.e. a sub-natural-model with levels of its own, contained in those of 𝒟, that is
  a model under the operations of 𝒟 (closed under `Π`, `lam`, `app` over its own metavariable
  types only). `lem:equaliser`: the equaliser is the sub-model with induced levels.
  `prop:minimality`: every monomorphism into `Syn` is an isomorphism. Proof: ℋ now consists of
  three sets `Ty_v^ℋ ⊆ Ty_m^ℋ ⊆ Ty_ℋ` defined by recursion on entries along `def:ctx-env`; good
  types have classes in the corresponding level of 𝒮; (∗) a telescope that is `ctx`/`env` in the
  sub-typing has good entries of that level (uses the premises "Θ env" of Π-Ty, Π-Tm, Π-TyEq);
  at the end (∗) for 𝒥 itself gives the levels. Checked by me rule by rule, not by a referee.
  Also the same day: `lem:tos-models` states the equivalence `Mod(ToS^ω) ≃ Mod(𝕋_ToS^ω)`.

**Step F. Chapter 4.** `chapters/theories.tex`: the old §4.1 "Signatures" (lines 26–320 of the
commit) is restored and adapted in F2 and F3; the old §4.2 "Theories and models" (lines 321–540)
is not restored. New sections, one per sub-step:

- F1 categories with representable maps, recalled, and the closure property (§6.1);
- F2 theories, environments, contexts, `Cl(Σ)` (§6.2);
- F3 the universal property (§6.3);
- F4 models, initiality, examples (§6.4);
- F5 second-order theories and conservativity (§6.5);
- F6 reduction to second order (§6.6);
- F7 limits of the framework (§6.7).

*First part of step F done 2026-11-30* (the user: "Cool. Write it up."; the session switched from
Fable to Opus midway). `chapters/theories.tex` now has 327 lines, 14 pages; scratch build 0
errors, 0 overfull, 0 undefined (with the two new bib entries added in the scratch copy only).

- §4.1 `sec:hogats`: `def:hogat` (a HOGAT is a raw context Σ with ⊢ Σ), `def:rank` (rank of an
  entry by recursion on hypotheses, equational ones included; order n = rank ≤ n), remark on
  counting (order 1 = GATs without sort equations but with equational premises; order 2 =
  SOGATs; n-th order logic has order n + 1), notation convention, examples
  `ex:categories` (1), `ex:dtt`, `ex:fol`, `ex:levels` (2), `ex:hol` (3 and n + 1), `ex:funsplit`,
  `ex:w-types`, `ex:ge-rules`, `ex:lambda-mu`, `ex:handlers` (3), `rem:non-examples`.
  `ex:levels` added 2026-12-01 on the user's request ("universe levels indexed by 'external'
  natural numbers, the kind that e.g. agda has"): `lvl : Type` with `lzero`, `lsuc`; Tarski
  universes `U(l)` over `ty` of `ex:dtt` with code `u(l)` and Π-code `pi` (Uemura Ex. 4.6.11);
  cites Coquand2018 §2 (Type_n(Γ), U_n for n ∈ ℕ, checked), Sterling2019 §4 (sort `lvl`, checked),
  `AgdaManual` (entry given in chat, not in the bib). Agda docs checked: `Set ℓ` has internal
  levels (`Level`, bound, `(ℓ : Level) → Set ℓ : Setω`); `Setωᵢ` does not support universe
  polymorphism.
- §4.2 `sec:cwr`: recollection, all cited and checked in the thesis text: `def:cwr` (3.2.1, 3.2.3),
  DFib_S (3.2.2, 3.1.12), `def:pi-closed` (D5), Rem. 3.2.11, 3.2.12, Gratzer–Sterling,
  `def:tt-model` (3.2.4, 3.2.5), `thm:uemura-initial` (5.4.2, 5.4.4), his Cl(T) (4.8.1, 4.8.3, 4.8.4).
- §4.3 `sec:semantics`: telescopes in a model of ToS^ω (notation paragraph: reindexing, lifts,
  tuples of terms, iterated Π_Δ, lam_Δ, app_Δ), `def:cl` (Cl(Σ) = environments over Σ in Syn,
  morphisms over Σ; representable = iso to projections of contexts), `lem:telescope-pullback`,
  `lem:pushforward` (pushforward telescope Π_ΔΨ with ev; currying bijection, natural),
  `prop:cl-cwr` (Proposition A, full proof: terminal, pullbacks of projections, products,
  equalisers via Id and canonical forms of metavariable types of Syn, every map ≅ projection of an
  environment by the graph argument, pushforwards; identities and composition),
  `prop:cl-pi-closed` (Proposition B), `def:hogat-model`, `thm:hogat-initial` (Uemura's initial
  model for Cl(Σ): base = environments ≅ contexts over Σ), `rem:hogat-models`.
- Checked by me only (user: "no referee, but double-check yourself"). Points checked: pullbacks
  in Syn of maps over Σ are pullbacks in Cl(Σ); equalisers with dependent components (types of
  a_j[e] and b_j[e] agree because a_{<j}[e] = b_{<j}[e]); Π_Δ(Id) entries have unique terms;
  naturality of the currying bijection; base case of the pushforward recursion.
- The auxiliary items of Chapter 3 that the old Chapter 4 cited are not used: §4.3 defines the
  telescope notation it needs in one paragraph and proves the pullback lemma itself.
- New citations, entries given to the user in chat (not in references.bib): `Abel2001`,
  `PlotkinPretnar2013` (the latter from memory). Other citations already in the bib:
  NordstromPeterssonSmith1990 (§7.2 funsplit, quoted; Ch. 15 W-types), SchroederHeister1984,
  Cartmell1986, GratzerSterling2021, KaposiXie2024, Uemura2021.
- Not yet written (next parts of step F): the universal property of Cl(Σ) (old Theorem 1), the
  concrete description of models, conservativity over SOGATs, reduction to second order, limits.

*Plan of 2026-11-30 for the rest of step F*: §6.0. Part A (Lemma E, the Π-closure as a reflection)
is approved; part B (the chapter around them, Theorems U, C, R, and the restructuring of §4.2–§4.3)
is proposed. It replaces the sub-steps F3–F7 above by F3a (P3 in Chapter 2), F3b–F3c, F4, F5, F6.

---

## 4. Chapter 2, §2.4: the framework

### 4.1 Raw syntax (`def:hypothetical`)

The non-equational conclusions and the conclusions over an arity Γ become

    𝔠₀(Γ) := {Type, type} ∪ Expr(Γ, ty),        κ_Type = κ_type = ty,   κ_B = tm,
    𝔠(Γ)  := 𝔠₀(Γ) ∪ { l =_B r | B ∈ Expr(Γ, ty),  l, r ∈ Expr(Γ, tm) }.

A *sort expression* is an element of `Expr(Γ, ty)`. Equations between sorts no longer exist.

Why there are no equations between sorts. It is the same restriction as the absence of sort
variables. In a CwR a sort is an object, a map into the object of its hypotheses, and not an
element of an object of sorts. Equality of objects is not invariant under equivalence (Uemura
§1.4.1), so an axiom equating two sorts would be a condition on interpretations that isomorphic
interpretations do not share, and no syntactic CwR would classify them; and a hypothesis equating
two sorts would need a subobject on which two families are equal, hence an object that classifies
sorts. Uemura's SOGATs exclude them too (Ex. 4.6.29: "type equalities are allowed in generalized
algebraic theories but not in SOGATs"). Little is lost: sort expressions are still judgementally
equal when their arguments are, the types of an object theory are elements of a sort and their
equality rules are equations between elements, and an isomorphism between two sorts can be
declared by two element slots and two equations. No theory of the dissertation uses a sort
equation.
Telescopes, slot entries, equational entries, the action of substitution (with
`Type[σ] := Type`) and `prop:tos-raw` are unchanged. The paragraph after the definition, which
lists two forms of equality judgement, is corrected to one.

### 4.2 Two derived forms

For a set of raw judgements, by recursion on the telescope, in the manner of
`def:derived-forms`:

**Γ ⊢ Θ ctx** (Θ is a *context* over Γ).

- `Γ ⊢ () ctx` iff `⊢ Γ`.
- `Γ ⊢ (Θ, A) ctx` iff `Γ ⊢ Θ ctx` and `A = [Δ]K` for a sort expression `K` such that
  `Γ.Θ ⊢ Δ ctx` and `Γ.Θ.Δ ⊢ K : type`.

**Γ ⊢ Θ env** (Θ is an *environment* over Γ).

- `Γ ⊢ () env` iff `⊢ Γ`.
- `Γ ⊢ (Θ, [Δ]B) env` iff `Γ ⊢ Θ env`, `Γ.Θ ⊢ Δ ctx` and `Γ.Θ.Δ ⊢ B : Type`.
- `Γ ⊢ (Θ, [Δ](l =_B r)) env` iff `Γ ⊢ Θ env`, `Γ.Θ ⊢ Δ ctx` and `Γ.Θ.Δ ⊢ l =_B r`.

This form, with `B : Type` against `B : type` and a separate clause for equations, was proposed to
the user on 2026-11-27 in place of a single clause "`Γ.Θ.Δ ⊢ J` for a sort expression or an
equation `J`", after they asked what distinguishes the two forms. The only difference between a
variable context and an environment is the conclusion of an entry: a sort in `type`, against a
sort in `Type` or an equation. The hypotheses of an entry form a variable context in both, and a
universe is a conclusion in neither.

An entry of a context is a *variable type*; an entry of an environment is a *metavariable type*.
Both forms are finite conjunctions of raw judgements with a side condition on the raw shape of the
entries, so they may stand as premises of rules (`def:rule`).

### 4.3 The rules

The generic rules of a typing (`fig:typing`) are unchanged. The rules of the framework are:

| Rule | Premises | Conclusion |
|---|---|---|
| Π-Ty | `Γ ⊢ Θ env`; `Γ.Θ ⊢ C` | `Γ ⊢ [Θ]C` |
| Π-TyEq | `Γ ⊢ Θ env`; `Γ ⊢ Θ′ env`; `Γ ⊢ Θ ≡ Θ′`; `Γ.Θ ⊢ C ≡ C′` | `Γ ⊢ [Θ]C ≡ [Θ′]C′` |
| Π-Tm (both ways) | `Γ ⊢ Θ env` | `Γ.Θ ⊢ u : C` iff `Γ ⊢ u : [Θ]C` |
| Π-TmEq | `Γ ⊢ Θ env`; `Γ.Θ ⊢ u ≡ u′ : C` | `Γ ⊢ u ≡ u′ : [Θ]C` |
| Type-Ty | `⊢ Γ` | `Γ ⊢ Type` and `Γ ⊢ type` |
| Incl | `Γ ⊢ B : type` | `Γ ⊢ B : Type` (and the same for ≡) |
| Elem-Ty | `Γ ⊢ B : Type` | `Γ ⊢ B` |
| Elem-TyEq | `Γ ⊢ B ≡ B′ : Type` | `Γ ⊢ B ≡ B′` |
| Eqn-Ty | `Γ ⊢ l : B`; `Γ ⊢ r : B` | `Γ ⊢ l =_B r` |
| Eqn-TyEq | `Γ ⊢ B ≡ B′`; `Γ ⊢ l ≡ l′ : B`; `Γ ⊢ r ≡ r′ : B` | `Γ ⊢ (l =_B r) ≡ (l′ =_B′ r′)` |
| Eqn-Tm (both ways) | | `Γ ⊢ l ≡ r : B` iff `Γ ⊢ ⋆ : l =_B r` |

Remarks for the prose of the section.

- Relative to the old figure there are three changes: the Π-rules require their telescopes to be
  environments; there is a second universe with the inclusion rule; equations are formed at a sort
  expression only.
- The environment premises on Π-TyEq, Π-Tm and Π-TmEq are needed because the presupposition rules
  are closure conditions. Without the premise, `Γ.(X : Type) ⊢ X : Type` would give
  `Γ ⊢ X : [X : Type]Type`, and by presupposition the entry `[X : Type]Type` would be well formed.
- Type-Ty needs no restriction. A hypothesis must be a metavariable type, so it cannot conclude
  with a universe, although `Type` is a well-formed type over every well-formed context.
- Π-TyEq was first stated to the user with the premises `Γ ⊢ [Θ]C` and `Γ ⊢ [Θ′]C′` in place of
  the two environment premises. The two forms are interderivable (context conversion one way,
  inversion the other). The user chose the form in the table, which makes all four Π-rules
  uniform.

### 4.4 The definition (`def:tos`)

The framework is the type theory over the relative monad of kinded expressions with the modules
of `def:hypothetical` and the rules of §4.3. Its syntax `Syn` is the contextual natural model of
`def:type-theory`. A *signature* is a well-formed context.

### 4.4a Layout of §2.4.2 (consolidated 2026-11-27; the user answered "Looks good" to the first statement)

Order of the section, about two pages:

1. Opening paragraph, kept from the old text.
2. Roles: a context of `ToS^ω` is a signature, its entries declare slots; the hypotheses of a slot
   are its metavariables and are assumed; the hypotheses of a metavariable are variables and are
   bound; what is bound inside a variable type is bound again. Assumed: an element of any sort,
   or an equation. Bound: an element of a sort in `type`. Uemura cited (Defs. 4.3.3–4.3.5), with
   the one difference that his variables bind nothing.
3. Definition of the two derived forms, in the style of `def:derived-forms`: five rules read as
   equivalences, by recursion on telescopes (two for `ctx`, three for `env`). Words: "variable context" (notation `ctx`),
   "environment" (`env`), "variable type", "metavariable type".
4. Example over `i : type` and a sort `o`: `(φ : [x : i] o)` is an environment; `(φ : [X : [x :
   i] o] o)` is one exactly when `o : type`; `(X : Type)` is not.
5. Three paragraphs on the rules: hypotheses (why all four Π-rules carry the environment
   premise), conclusions (two universes, inclusion, equations at a sort expression), directions
   and converses (forward references to `prop:inversion` and `fig:tos-admissible` of step D).
6. Remark comparing with Uemura's rules: his split is in the grammar, ours in two predicates;
   his three application rules against our one; no propositions on our side.
7. The figure, label `fig:tos`: Π-Ty, Π-TyEq, Π-Tm (double line), Π-TmEq, Type-Ty (one rule,
   two conclusions), Incl-Tm, Incl-TmEq, Elem-Ty, Elem-TyEq, Eqn-Ty, Eqn-TyEq, Eqn-Tm (double
   line).
8. `def:tos`, over the relative monad of kinded expressions. A double line stands for the rule
   drawn and the rule that exchanges its conclusion with its last premise.

Consistency edits with the step: the sentence after `def:hypothetical` loses "families and"; the
chapter introduction says "kinded expressions" where it said 𝔼.

Rank is that of Chapter 1 (`\rank` of an arity): a variable type of rank n is one whose arity has
rank n, and the order of a theory is the largest rank of the arities of its slots (`all_n` has
rank n + 1). Chapter 1 motivates rank 3 by abstraction over symbols; under the new rules that is
well formed only when the sorts involved are in `type`.

### 4.5 Statements of §2.4.3

**L1 (lifting, `lem:lifting`).** Unchanged: it uses only the generic rules. **[adapts, verbatim]**

**L2 (contexts and environments).** In the framework:

1. `Γ ⊢ Θ ctx` implies `Γ ⊢ Θ env`, and `Γ ⊢ Θ env` implies `⊢ Γ.Θ`;
2. if `Δ ⊢ σ : Γ` and `Γ ⊢ Θ env`, then `Δ ⊢ Θ[σ] env`, and the same for contexts;
3. `Γ ⊢ Θ₁ ⋈ Θ₂ env` iff `Γ ⊢ Θ₁ env` and `Γ.Θ₁ ⊢ Θ₂ env`, and the same for contexts.

**[sketch]**: (1) by Incl, Elem-Ty and Π-Ty; (2) by L1 and the substitution rules; (3) by
unfolding.

**P1 (inversion, `prop:inversion`).**

1. If `Γ ⊢ [Θ]C`, then `Γ ⊢ Θ env` and `Γ.Θ ⊢ C`. If `Γ ⊢ B`, then `Γ ⊢ B : Type`. If
   `Γ ⊢ l =_B r`, then `Γ ⊢ l : B` and `Γ ⊢ r : B`.
2. If `Γ ⊢ [Θ]C ≡ [Θ′]C′`, then `Γ ⊢ Θ ≡ Θ′` and `Γ.Θ ⊢ C ≡ C′`. Two equal conclusions have the
   same form, and `Type` and `type` are not equal. If `Γ ⊢ B ≡ B′`, then `Γ ⊢ B ≡ B′ : Type`. If
   `Γ ⊢ (l =_B r) ≡ (l′ =_B′ r′)`, then `Γ ⊢ B ≡ B′`, `Γ ⊢ l ≡ l′ : B` and `Γ ⊢ r ≡ r′ : B`.
3. If `Γ ⊢ u ≡ u′ : [Θ]C`, then `Γ.Θ ⊢ u ≡ u′ : C`.

**[adapts]**: the proof by an "invertible" sub-typing and minimality, with the environment
condition added to invertibility and L2(2) for stability.

Checked rule by rule on 2026-11-29; the adapted definitions are these. A conclusion `C` is
*invertible* over Δ if it is a universe; or `C = B` and `Δ ⊢ B : Type`; or `C = (l =_B r)`,
`Δ ⊢ l : B`, `Δ ⊢ r : B` and `Δ ⊢ B : Type`. An entry `[Θ]C` is invertible over Γ if
`Γ ⊢ Θ env`, every entry `Θ_i` is invertible over `Γ.Θ_{<i}`, `Γ.Θ ⊢ C`, and `C` is invertible
over `Γ.Θ`; so `Γ.[Θ]C` is invertible iff `Γ ⊢ Θ env` and `Γ.Θ.C` is invertible. Two entries
are *invertibly equal* if `Γ ⊢ Θ ≡ Θ′`, `Γ.Θ ⊢ C ≡ C′`, the conclusions have the same form (the
same universe, two sort expressions, two equations), `Γ.Θ ⊢ B ≡ B′ : Type` for sort expressions,
and `B ≡ B′`, `B ≡ B′ : Type`, `l ≡ l′ : B`, `r ≡ r′ : B` for equations. The cases that change:
Π-Ty, Π-Tm (both ways) and Π-TmEq carry the environment premise into the condition; Π-TyEq uses
its premise `Γ ⊢ Θ′ env` for the invertibility of `Γ.[Θ′]C′` (without that premise one would need
that being an environment is invariant under equality, which needs generation); Refl-Tm uses the
upward Π-Tm with the environment from invertibility; Type-Ty, Incl-Tm and Incl-TmEq are
immediate; Eqn-Ty, Eqn-TyEq and both directions of Eqn-Tm are as before with `B : Type` in place
of "`c` invertible".

Consequence, to be stated: the well-formed contexts are exactly the telescopes of entries `[Φ]C`
with `Φ` an environment over the earlier entries and `C` one of `Type`, `type`, a sort expression
in `Type`, or an equation between elements of a sort.

**P2 (admissible rules, `fig:tos-admissible`, `prop:tos-admissible`, `rem:app`).** App, App-Eq,
Hyp, Conv-Elem, Inst and Inst-Eq as now, with `c` ranging over the new non-equational conclusions
and equations at a sort expression. **[adapts]**

Changes found on 2026-11-29: Conv-Elem has the premise `Γ ⊢ B ≡ B′ : Type`; the claim
`Γ.Θ ⊢ η(x) : c` for `x : [Θ]c ∈ Γ`, and with it App, Hyp and Inst, uses the upward Π-Tm, whose
environment premise comes from P1(1) (by Presup-Tm), so P2 now depends on P1.

**P3 (generation for terms).** `Γ ⊢ x(t) : c` iff `x : [Θ]c′ ∈ Γ`, `Γ ⊢ t : Θ`, and either
`Γ ⊢ c′[t] ≡ c`, or `c′ = type` and `c = Type`. In particular a sort expression is in `type` iff
its head slot is declared in `type`. **[done 2026-12-01, `prop:generation`]**: minimality again,
for the hereditary form of the statement (the arguments satisfy it too); the case of substitution
follows the recursion of hereditary substitution. The old text had no such statement. The written
proof also needs *good* contexts (sides of equations generated), because the upward Eqn-Tm turns
evidence for an equation into a term equality; see `chapter4-plan.md` §4.

Why it is needed. In this calculus substitution is a rule and application is admissible, so a
derivation of `Γ ⊢ x(t) : c` may end with a substitution and then says nothing directly about the
arguments `t`. P3 is the converse of App: the arguments of a well-typed application are well
typed. Every induction on the structure of terms needs it, and the one such induction is the
uniqueness half of Theorem 1 (§6.3, generation). In a calculus where application is a rule and
substitution a theorem, as Uemura's, the same step is an induction on derivations. Its place is
decision D3.

Analysis of 2026-11-29 (before step D). Two forms.

- *Head form*: if `Γ ⊢ S(t) : type`, then `S` is declared in Γ with conclusion `type`. Proof by
  minimality in about ten lines: remove from the judgements the `u : [Θ]type` (and the equalities
  at `[Θ]type`) whose head is declared in `Type`; the result is closed under all rules. For
  Subst-Tm one uses `x(t)[σ] = σ(x)[⟨p, t[σ]⟩]` (unit law and `lem:instantiation`), that the head
  of `σ(x)` is a slot of Δ because no entry of an environment has kind `ty` (P1(1)), and that
  `⟨p, t[σ]⟩` keeps the slots of Δ. This is all that `ex:ctx-env` needs.
- *Full form* (the statement above). The direction from left to right is a typed counterpart of
  `lem:substitution`, about a page. Plan of the proof: call a term `x(t)` of `[Θ]c` over Γ
  *generated* if the statement holds for it over `Γ.Θ` and, recursively, each argument `t_i` is
  generated at `Ψ_i[t_{<i}]`; show (V) variables `η(x)` are generated, by induction on the shape;
  (C) generatedness is invariant under equality of contexts and entries, by induction on the
  term; (S) if the components of `τ : Δ → Γ` are generated and `u` is, then `u[τ]` is, by
  induction on the pair (largest rank of a shape at which τ is not a variable, `u`): the typing
  part of every claim is free because the judgements are closed under substitution, and in the
  hereditary case `x(t)[τ] = τ(x)[⟨p, t[τ]⟩]` the second substitution is not a variable only on
  the arity of `x`. Then the generated judgements, with types and contexts whose terms are
  generated, form a typing closed under the rules, as in P1. Not written.

Users of the full form: the uniqueness half of Theorem 1 as planned in §6.3; also the statement
that being a variable context or an environment is invariant under equality of telescopes
(`B : type` and `B ≡ B′ : Type` give `B′ : type` only through the arguments of `B′`). The
definitions of Chapters 3 and 4 do not need that invariance, because Π-TyEq has both environment
premises. To check at F3: whether uniqueness in Theorem 1 can be derived from initiality (a
section of the iso-inserter of two morphisms, compared with the identity) instead of an induction
on terms; if so the full form is not needed.

---

## 5. Chapter 3: initiality of the syntax

### 5.1 Models of the framework (`def:model`, `def:ttos`)

Decided by the user on 2026-11-27 (was D4): several sorts of types, not predicates on one sort.

A *model of the framework* is a natural model (𝒟, ϖ : Tm → Ty) with:

1. *Three sorts of types.* Besides `Ty`, presheaves `Ty_v` of variable types and `Ty_m` of
   metavariable types, with maps `Ty_v → Ty_m → Ty`. Contexts are extended by types in `Ty`, and
   the terms of a variable or metavariable type are those of its image in `Ty`.
2. *Universes.* Closed types `U_r` and `U`; an inclusion `i : [U_r] → [U]`; decodings
   `El : [U] → Ty_m` and `El_r : [U_r] → Ty_v`, with `El(i(S))` the image of `El_r(S)`.
3. *Dependent products,* one for each level, compatible with the maps of item 1:
   - `Π_v(A, C) ∈ Ty_v(Γ)` for `A ∈ Ty_v(Γ)` and `C ∈ Ty_v(Γ.A)`;
   - `Π_m(A, C) ∈ Ty_m(Γ)` for `A ∈ Ty_v(Γ)` and `C ∈ Ty_m(Γ.A)`;
   - `Π(A, C) ∈ Ty(Γ)` for `A ∈ Ty_m(Γ)` and `C ∈ Ty(Γ.A)`,
   with `lam` and `app` mutually inverse and stable under substitution: the pullback square of
   the current definition for the polynomial functor of ϖ restricted to `Ty_m`.
4. *Equations between elements.* `Id(l, r) ∈ Ty_m(Γ)` for `l, r : El(S)`, with `refl`, reflection
   and irrelevance: the pullback square of the current definition, at the types `El(S)` only.

Morphisms preserve all of this strictly. The theory of models is the generalised algebraic theory
extending that of natural models by these sorts and operations. To settle when writing: whether
the maps of item 1 are required to be injective (not needed for initiality), and the exact list
of compatibility equations.

Relative to the old `def:model`: a second universe with `i`; the two new sorts of types; `Π` is
defined over metavariable types only; `Id` is defined at elements only, no longer at the universe.
A model of the old kind with a chosen sub-universe is a model of the new kind, with
`Ty_v = Ty_m = Ty`.

In `Syn` the three sorts are the variable types, the metavariable types and all well-formed
entries, each up to judgemental equality, and the maps between them leave the raw entry unchanged.

Below, "`V`-type" and "`M`-type" abbreviate variable type and metavariable type, that is, elements
of `Ty_v` and of `Ty_m`.

Discussion of 2026-11-29 (the user: "Two subpresheaves of types plus two universes (why not
three) seems a bit much"; "everything looks good" after the answer below, except the question
whether the packaged notion is standard).

- The data cannot be reduced. Three levels of types are forced: signatures are contexts (top
  level, and the sorts must be elements of a type so that a context can declare one), and
  variables bind variables (the variable types are a class closed under their own products; in a
  rendering of Uemura's framework the binder would range over the sorts of `type` directly). Two
  universes, not three: a sort has two roles only (assumed; assumed and bound); the top level has
  no type of sorts.
- Presentation agreed in substance: three levels of types `Ty_v → Ty_m → Ty` with coercions
  commuting with the connectives, as in Coquand's cumulative cwfs (algebraic form: Sterling,
  arXiv 1902.08848, §§4.1–4.2, checked in the PDF: sorts `Ty_α(Γ)`, lifts `⇑`, `⇑Π(A, B) =
  Π(⇑A, ⇑B)`, elements of a lifted type unchanged; he cites Coquand, arXiv 1810.09367), and for
  each of the two lower levels a universe à la Tarski of its sorts. Not standard, so not to be
  called a "universe": the pair (level, type of sorts) with a decoding that is not a bijection;
  in the standard hierarchy the elements of the universe are exactly the types of the level
  (Sterling §4.3). Two further differences from a cumulative cwf: the products take their domain
  from the level below, and the universes hold sorts only.
- Uemura has no models of his framework, on purpose (thesis, Introduction: a model of a theory as
  "a model of the logical framework equipped with additional structure … does not coincide with
  the usual notion of a model of a type theory"). His semantic notion is the CwR; in the proof
  of Thm. 4.8.18 he interprets syntax in the presheaves over a CwR with Hofmann's split universe
  `typeof_X : term_X → Type_X` (§4.8.2), which is one model in our sense, with sorts and types
  of a level coinciding.
- Level of detail, agreed by the user: minimal in the text (strategy, the definitions needed to
  state the interpretation, statements, the non-routine proofs: `Syn` is a model as one
  proposition with a table, minimality in a few lines, the hereditary case of the substitution
  lemma, soundness), with the full proofs written and refereed in a scratch copy first and kept
  out of the text. Open: whether the display of the GAT `def:ttos` with `lem:tos-models` and
  `lem:mod-limits` stays (they serve only the equaliser used for uniqueness, which has a direct
  two-line proof); the user asked what this suggestion means.

Decisions of 2026-11-29, later (the user's words): "Keep the GAT presentation" (so `def:ttos`,
`lem:tos-models`, `lem:mod-limits` stay, adapted to the three levels); "Pace: all at once" (the
whole chapter in one go, not section by section); "The name coe is fine". The remark on atoms
(old `rem:atoms`, which the user had completed themselves) was shown to them with a proposed
rewording; undecided. Proposed form of `def:model`, put to the user: one commuting diagram for
levels and sorts (`[U_v] → [U_m]` over `Ty_v → Ty_m → Ty`), products "of each level over the
level below, the lowest over itself" as `Π : P_{ℓ⁻}(Ty_ℓ) → Ty_ℓ` commuting with `coe` plus the
one pullback square for `lam` at the top level, and the pullback square for `Id` over the
elements of the sorts of `U_m`; gloss: `Ty`, `Ty_m`, `Ty_v` are the types of slots, of
metavariables and of variables, and the three products say that a slot binds metavariables, a
metavariable binds variables and a variable binds variables.

Further decisions of 2026-11-29 (the user): "Drop the atoms remark"; the whole chapter is
written in one go; further points are discussed first. Correction of my drawing of the square for
`Id`: its right side is `ϖ : Tm → Ty` and its bottom side the composite `coe ∘ Id` into `Ty`; the
elements of sorts are written `Tm_El`, not `E` (which is the module of raw equations). Found
while preparing: (a) the part of the old Chapter 4 to be restored (lines 26–320) cites
`lem:iterated-pairing` eight times and `def:type-telescopes`, `def:iterated-pairing`,
`def:generic-term`, `eq:iterated-stability`, so these stay in Chapter 3 at any level of detail;
(b) `Sterling2019` and `Coquand2018` are not in `references.bib` (needed only for the sentence
that places the levels in the literature); (c) new relative to the old proof: a model may have
`U_v = U_m`, so the interpretation of a sort expression at `U_m` is read off the boundary of its
head in the environment (`i` applied when the head has boundary `type`), which is the semantic
counterpart of Incl-Tm and of `prop:sorts-of-type`; (d) the full adapted proofs should be kept
durably, the scratchpad being volatile. Put to the user: (a) as information, (b) and (d) as
questions, plus the defaults on omitted verifications (one sentence each, no appendix) and on
notation (`El` and `Π` overloaded across levels, subscripts on `U` and `Ty`, `coe` silent outside
the definition and the GAT).

Decisions and checks of 2026-11-29, last round before writing. The user agreed to all defaults
(the three auxiliary items stay; omitted verifications get one sentence each; `El`, `Π`
overloaded, `coe` silent outside the definition and the GAT), answered "Ok." to keeping the full
proofs in a file of the repository that is not built (`dissertation/notes/initiality-full.tex`),
and added `Sterling2019` and `Coquand2018` to the bibliography. They asked for the definition to
be rechecked and for the precedents of the GAT.

Precedents, checked in the downloaded texts:

- Kovács–Kaposi, "Large and infinitary quotient inductive-inductive types" (arXiv 2006.11736),
  Def. 1 "Notion of model for the theory of signatures": a CwF with "a universe `U : Ty Γ` with
  decoding `El`", an "inductive function space `Π : (a : Tm Γ U) → Ty (Γ ▷ El a) → Ty Γ`" with
  `app`, `lam`, and "an identity type `Id : (a : Tm Γ U) → Tm Γ (El a) → Tm Γ (El a) → Tm Γ U`
  with `Refl`, equality reflection and UIP"; "a signature is given as a typing context".
- Kaposi–Xie (FSCD 2024, key `KaposiXie2024`), Def. 14 (first-order model of ToS: CwF with ⊤, Σ,
  a universe `U`, `El`, "a function space with domain in U", strict equality with reflection) and
  Def. 15 (ToS⁺: "another universe `U⁺` that is a subuniverse of `U`, i.e. `el⁺ : Tm Γ U⁺ →
  Tm Γ U`", and "`U` is closed under functions with `U⁺`-domain" by a code `π⁺` with an
  isomorphism `lam⁺`/`app⁺`); `U⁺` is "a new universe of sorts for which variables are allowed".
  Def. 10 and the text after it: "a category with ℕ-many families equipped with familywise
  Π-types, universes and a one-step upwards lifting between the families".
- Sterling (arXiv 1902.08848), §4: a sort `Ty_α(Γ)` per level, lifts `⇑`, "pi lifting"
  `⇑Π(A, B) = Π(⇑A, ⇑B)`, "element lifting" `El(Γ ⊢ A) = El(Γ ⊢ ⇑A)` and "context lifting" as
  equations of sorts and objects; universes à la Russell by `El(Γ ⊢ U_α) = Ty_α(Γ)`.

Assessment given to the user: the pattern (a framework's models are CwFs with a Tarski universe
of sorts, a sub-universe of bindable sorts with an inclusion, products with restricted domain,
identity types of elements of sorts with reflection, a signature being a context) is that of
Kovács–Kaposi and Kaposi–Xie; the levels with strict coercions are those of Sterling. Not in
those sources: the binder types as levels of their own instead of codes in the universes. It is
forced by the syntax (no function sorts); following Kaposi–Xie exactly would need a syntax with
`lam`/`app` as term formers. A model in their sense is not automatically one in ours, since they
ask for an isomorphism of terms where we ask for the equation `coe Π(A, C) = Π(coe A, coe C)`;
that equation is needed for `⟨_⟩ : Env(𝒟) → 𝒟` to be a morphism of models. Our GAT has no
equations of sorts, because terms are indexed by the top level only.

**Fault found on 2026-11-29 while working out the full proofs (before anything was written); the
user had said "Go ahead."; reported to them, decision pending.** With coercions that need not be
injective, the existence half of initiality does not go through for the calculus as it stands.
Π-TyEq equates `[Θ]C` and `[Θ′]C′` when the entries of Θ and Θ′ are equal *as types*. In a model
with sorts `Ty_v → Ty_m → Ty`, the product takes its binder as an element of `Ty_m`, and two
metavariable types with the same image in `Ty` need not be equal (nor `Π(A, C)` and `Π(A′, C)`
for them). So soundness of Π-TyEq needs: entries equal as types are equal as metavariable types,
and hereditarily: two sorts of `type` that are equal in `Type` are equal in `type` (the converse
of Incl-TmEq on sorts of `type`). The calculus does not give this outright; I believe it holds
(the only equalities between sorts come by congruence from equal arguments), but a proof needs a
generation theorem for equalities, which is the typed hereditary-substitution development we
decided not to do. In the environment model the failure is visible as: `coe` on semantic entries
applies `i` to the boundaries of the variable telescope, so equal images do not give equal
metavariable entries.

Options put to the user:
- A (recommended). Subpresheaves `Ty_v ⊆ Ty_m ⊆ Ty` in place of sorts with coercions. A
  metavariable type is then a type, so equality in `Ty` is all there is, and the calculus is
  sound as it stands. The definition gets shorter: one `El : [U_m] → Ty_m` whose composite with
  `i` lands in `Ty_v`; one `Π : P_m(Ty) → Ty` with `lam`, restricting to `P_v(Ty_m) → Ty_m` and
  `P_v(Ty_v) → Ty_v`; `Id` valued in `Ty_m`; no `coe`, no commutation equations. In the GAT the
  two subpresheaves are sorts `V(A)`, `M(A)` over a type `A` with at most one element (the device
  of `rem:uemura-rules` for propositions), and the closure conditions are operations producing
  their elements. The interpretation still reads the universe of a sort off its head (`U_v = U_m`
  is possible). Semantic entries are of one kind with two hereditary predicates. For Chapter 4,
  the levels of the presheaf model are the images of the classes of maps. This reverses the
  user's preference of 2026-11-27 for sorts (D4) and the definition with `coe` they approved; the
  sentence on cumulative cwfs goes (the entries `Sterling2019`, `Coquand2018` stay unused).
- B. Keep the coercions and change Π-TyEq to compare hypotheses as environments: two new derived
  forms `Γ ⊢ Θ ≡ Θ′ ctx` (hereditary, sorts compared in `type`) and `Γ ⊢ Θ ≡ Θ′ env`; `Syn`
  then has three equivalence relations on variable types. Reopens §2.4.2 and §2.4.3.
- C. Keep everything and prove the converse of Incl-TmEq on sorts of `type`; needs generation for
  equalities.

**Decision of 2026-11-29: option A** ("Option A sounds perfectly acceptable"). The model has
subpresheaves `Ty_v ⊆ Ty_m ⊆ Ty`; this supersedes the description with coercions above and the
user's earlier preference for sorts (D4). Before writing, the user asked for the revised
definition, the GAT and the exact difference from the previous plan; given to them as follows.

*Definition.* A natural model `(C, ϖ)` with (1) subpresheaves `Ty_v ⊆ Ty_m ⊆ Ty`, closed types
`U_v`, `U_m`, `i : [U_v] → [U_m]`, `El : [U_m] → Ty` with image in `Ty_m` and with `El ∘ i` in
`Ty_v`; (2) `Π : P_m(Ty) → Ty` and `lam : P_m(Tm) → Tm` forming a pullback square with `ϖ`, with
`Π` restricting to `P_v(Ty_m) → Ty_m` and `P_v(Ty_v) → Ty_v`; (3) `Id : Tm_El ×_[U_m] Tm_El →
Ty` with image in `Ty_m`, and `refl : Tm_El → Tm`, forming a pullback square with `ϖ` and the
diagonal. Morphisms preserve the two subpresheaves and all operations strictly.

*GAT.* Over the theory of natural models: sorts `V(A)`, `M(A)` for `A : Ty(Γ)`, each with the
axiom that two elements are equal; `m : V(A) → M(A)`; stability `sub` for both; `U_v`, `U_m`,
`i`, `El : Tm(Γ, U_m) → Ty(Γ)`, `el : M(El S)`, `el : V(El(i S))`; `Π : [A, p : M(A), C]`,
`lam`, `app`; `π : V(A), M(C) → M(Π(A, C))`, `π : V(A), V(C) → V(Π(A, C))`; `Id`, `id :
M(Id(l, r))`, `refl`, reflection, irrelevance. A model in the sense of the definition is a model
of the GAT with `V(A)`, `M(A)` the truth values of membership; the forgetful functor records six
sets (objects, morphisms, types, terms, variable types, metavariable types).

*Soundness, checked rule by rule this time (by reasoning, not yet written):* equality of types in
the set of interpretable judgements is equality of semantic entries, which remember the sort of a
conclusion and the telescope of a product; so Eqn-TyEq is sound although `El` need not be
injective, Π-TyEq is sound because a metavariable type is a type, and Incl-Tm, Incl-TmEq are
sound through `i`, the universe of a sort expression being read off its head (a model may have
`U_v = U_m`). Semantic entries are of one kind; "variable" and "metavariable" are hereditary
conditions on them (a variable entry has a variable telescope and a sort in the image of `i`).

*Differences from the previous plan:* no `coe`; one `El` instead of two; one `Π` with two closure
conditions instead of three with two commutation equations; the GAT has predicates instead of
sorts of types with actions; `lem:tos-models` identifies the two notions up to the choice of the
one element; no sentence on cumulative cwfs (entries `Sterling2019`, `Coquand2018` unused); one
kind of semantic entry instead of three with coercions. Unchanged: the theorem, the strategy,
the sections, the level of detail, the GAT being displayed, the single `lam`, `Id` indexed by
the sort, the auxiliary items kept for Chapter 4, the order of work, the file for full proofs.

### 5.2 The theorem

**Theorem 0 (initiality of the syntax, `thm:initiality`).** `Syn` is the initial model of the
framework. **[adapts]**

In `Syn`: `U = Type`, `U_r = type`, `El(B) = B`, `i(B) = B`, `Π(A, [Θ]C) = [A ⋈ Θ]C`,
`lam` and `app` are identities on raw terms, `Id(l, r) = (l =_B r)`, `refl = ⋆`; `M` and `V` are
the metavariable types and the variable types of §4.2.

### 5.3 What changes, section by section

| Current | Change |
|---|---|
| `def:model`, `def:ttos`, `lem:tos-models` | as in §5.1 |
| `rem:atoms` | the atoms are the types `El(S)` only |
| `lem:mod-limits`, `def:sub-model`, `lem:equaliser` | add `i` and the two new sorts of types to the list of structure; the forgetful functor records six sets |
| `lem:raw-structure` | add `U_r`, `i`; `Π` defined when the first argument is a metavariable type |
| `lem:rules-closure`, `prop:syn-model` | closure under the three `Π` uses P1(1) and L2(3); the variable and metavariable types of `Syn` are the classes of those of 𝒲 |
| `prop:minimality` | the rules defining ℋ gain the cases of `type` and of the environment condition; a sub-model has its own variable and metavariable types, so the conclusion includes that those of `Syn` are generated by the constructors |
| §3 Interpretation | semantic telescopes are telescopes of `M`-types; the interpretation of `[Θ]C` is defined when each entry of Θ is interpreted in `M`; a slot declared in `type` and used at `Type` is interpreted through `i` |
| `prop:typing-relation`, `thm:initiality` | closure under the new figure |

A by-product worth a remark: by minimality every type of `Syn` is `Π_Θ(c)` for a telescope Θ of
`M`-types and an atom `c`, every `M`-type is `Π_Δ(El S)` or `Π_Δ(Id(l, r))` for a telescope Δ of
`V`-types, and every `V`-type is `Π_Δ(El(i S))`. So the canonical forms of types are obtained
without inspecting raw syntax.

---

## 6. Chapter 4: theories

### 6.0 Plan of 2026-11-30: Chapter 4 around the Π-closure

**The current plan for Chapter 4 is `chapter4-plan.md` (2026-12-01).** It consolidates parts A–C
below, records the statements and the division of the work into passes, and supersedes them where
they differ. The text below records how it was reached.

*Status.* Part A records what the user approved on 2026-11-30 ("this is very good. yes, record it
in the plan."). Part B is the plan built on it, proposed the same day on the user's request ("State
the plan for moving forward … Try to find as conceptual a framing as possible, centered around the
reflection and the lemma"), and awaits the user's go. Where §6.1–§6.6 differ, this section
supersedes them; §6.7 and §6.8 stand.

*Update, same day.* The user declined general models in Chapter 4: "I'd rather not ever talk about
arbitrary models D of ToSomega". So `Env_𝒟(G)` and "sort-generated" in part B are withdrawn:
Propositions A and B stay about `Syn`, and 𝐄(𝒞) appears only in Lemma E and in the existence half
of the universal property. The user set the organising principle: "Pi-closed CwRs are to hogats
what CwRs are to sogats". The statements of part B are being re-settled around it, in chat, before
anything is written. **Part C below supersedes part B.**

**C. The framework of the chapter, as settled in discussion (2026-11-30 to 2026-12-01).**
Approved on 2026-12-01: C.1 and C.2. The user wrote: "I like both the categorical description of
the (Pi-closed) CwR generated by Sigma …, and Pi-closure as a left biadjoint. Record both." C.3
records the state of the discussion; the user has not yet confirmed it as a list.

*C.1 The CwR presented by a theory.* Let 𝒦 be the (2,1)-category of CwRs or that of Π-closed CwRs.
Let A be a slot with hypotheses Θ. Then the CwR of Σ.A is obtained from that of Σ by *freely
adjoining A*: it is a bipushout in 𝒦 of `Cl(Σ) ← Cl(∂A) → Cl(A_gen)`, whose left map picks out
the data on which A sits. The cells are the CwRs of tiny theories:

| slot | boundary ∂A | generic cell A_gen | the attaching map picks |
|---|---|---|---|
| `[Θ]Type` | `(X : Type)` | `(X : Type, Y : [x : X] Type)` | Θ |
| `[Θ]type` | `(X : Type)` | `(X : Type, Y : [x : X] type)` | Θ |
| `[Θ]B` | `(X, Y)` | `(X, Y, s : [x : X] Y(x))` | the map `Θ.(x : B) → Θ` |
| `[Θ](l =_B r)` | `(X, Y, s, s′)` | the same with the axiom `[x] s(x) = s′(x)` | l and r |

Dually, `𝒦(Cl(Σ.A), 𝒞)` is the pseudo-pullback of `𝒦(Cl(Σ), 𝒞)` and `𝒦(Cl(A_gen), 𝒞)` over
`𝒦(Cl(∂A), 𝒞)`. The cells represent `k(𝒞)`, `k(𝒞^→)`, `k(R_𝒞)`, arrows with a section, and pairs of
equal sections, so this is exactly the list.

So "Cl(Σ) is the free Π-closed CwR on Σ" means: Cl turns each slot into a cell attachment. This is a
presentation by generators (the sort and element slots) and relations (the axioms), with the
hypotheses as attaching data. The order of the theory decides the (2,1)-category: a slot of order
≥ 3 is attached along an object that binds a function variable, and such objects exist only among
Π-closed CwRs.

Provenance, checked in the thesis:
- The phrase "freely adjoining" and the notion of a free CwR generated by a diagram are Uemura's
  (§3.2; Exs. 3.2.6–3.2.7).
- So is the list: stated after his Prop. 4.8.4 and derived after Thm. 4.8.18 (pp. 132–133), as
  pullback squares of groupoids.
- His definition of Cl(T) is syntactic (Defs. 4.8.1, 4.8.3); its universal property is Thm. 4.8.18,
  through interpretations in presheaves.
- Ours: the bipushout form with the tiny theories as cells. It is equivalent to his squares.

*C.2 The Π-closure as a left biadjoint.* `(−)^Π`, from CwRs to Π-closed CwRs, is left biadjoint to
the inclusion. A Π-closure of 𝒞 is a morphism `η : 𝒞 → 𝒞^Π` into a Π-closed CwR such that restriction
along η is an equivalence `CwR(𝒞^Π, 𝒟) ≃ CwR(𝒞, 𝒟)` for every Π-closed 𝒟.

As a left biadjoint it preserves bipushouts, and it sends each cell of C.1 among CwRs to the
corresponding cell among Π-closed CwRs. Hence it sends the presentation of `Cl_so(Σ)` to that of
`Cl(Σ)`: `Cl(Σ) ≃ Cl_so(Σ)^Π`, the same presentation read in two (2,1)-categories.

Existence of Π-closures for all small CwRs is not needed. It should follow from Uemura's Prop. 5.3.3,
Π-closed CwRs being the objects local for one morphism between compact CwRs; this is not checked.
What the argument uses is weaker: a reflection preserves those pushouts whose objects have
reflections. This runs by induction on Σ, with Theorem 1 and the conservativity theorem supplying
the reflections at each stage.

*C.3 The results, as discussed.*
- **Theorem 1 (free).** For every HOGAT Σ, `Cl(Σ)` is the Π-closed CwR presented by Σ. Existence
  comes from Lemma E and Chapter 3; uniqueness from generation, which needs P3. This is the
  technical core.
- **Conservativity.** For a SOGAT Σ, let `Cl_so(Σ)` be the full sub-CwR of `Cl(Σ)` on the
  environments of rank ≤ 1, with the projections of contexts of rank 0 as representable maps. Then
  `Cl_so(Σ)` is the CwR presented by Σ.
  - Proof: existence goes through the Yoneda embedding into presheaves, which form a Π-closed CwR,
    and Theorem 1; uniqueness is generation.
  - Unwound against any free CwR F on Σ, the comparison `F → Cl_so(Σ)` is full (no fewer
    second-order terms), faithful (no new equations), and essentially surjective.
  - The proof has the shape of normalization by evaluation: evaluate in presheaves on F, read back
    by Yoneda, and soundness comes from uniqueness.
  - The full sub-CwR `Cl_so(Σ) ⊆ Cl(Σ)` is trivially fully faithful. The content of the theorem is
    the characterization.
- **Corollaries.**
  - `Cl(Σ) ≃ Cl_so(Σ)^Π`, by C.2.
  - Adequacy: `Cl_so(Σ) ≃ Cl_U(T_Σ)`, since both are presented by the same slots. Only bookkeeping on
    the slot data remains.
- **Reduction.** `Cl(Σ) ≃ Cl(Σ_so)`, where Σ_so names the variable types bound by the slots,
  innermost first and left to right. The proof combines the naming lemma (from Theorem 1 and Prop.
  B) with an isomorphism in Syn given by β and η.
- Only Syn and 𝐄(𝒞) appear as models of ToS^ω in Chapter 4. Propositions A and B stay about Syn.
- No longer used: `Env_𝒟`, "sort-generated", the gluing argument. Σ^Π (all function types named)
  remains only as an optional remark.

**A. The two facts the chapter is organised around.**

1. *Lemma E: Π-closedness is the rule of ToS^ω that variable types are closed under Π.* For a small
   CwR 𝒞, presheaves on 𝒞 carry the structure of `def:model`: `Ty_m` and `Ty_v` are the small
   families whose fibres over representables are Yoneda images of maps, resp. of representable
   maps; `U_m` and `U_v` are Hofmann–Streicher universes of these; `Π` and `Id` are those of
   presheaves. Every clause holds for every CwR except possibly the restriction
   `Π : P_v(Ty_v) → Ty_v`, and

   > 𝒞 is Π-closed iff 𝐄(𝒞) is a model of ToS^ω.

   Products of metavariable types over variable types exist because representable maps are
   exponentiable and the Yoneda embedding preserves pushforward along them; `Id` because 𝒞 has
   equalisers. **[sketch]**, adapting the old `lem:presheaf-model` (commit `6697c98`) to two
   universes and levels. Uemura's version in the ∞-setting (checked in the thesis): his theory of
   type theories R∞ (Def. 6.2.18) has unit and Σ-type structures on ∂_R and a (∂_R, ∂, ∂)-Π-type
   structure; by his Prop. 6.2.17, a further (∂_R, ∂_R, ∂_R)-Π-type structure exists iff
   pushforwards of representable maps along representable maps are representable. So CwRs are to
   Uemura's LF what Π-closed CwRs are to ToS^ω, and a Π-closed CwR is one whose representable maps
   form a universe closed under 1, Σ and Π (1 and Σ: see the correction below).
2. *The Π-closure is a reflection.*

   > A *Π-closure* of a CwR 𝒞 is a morphism of CwRs η : 𝒞 → 𝒞^Π into a Π-closed CwR such that
   > restriction along η is an equivalence `CwR(𝒞^Π, 𝒟) ≃ CwR(𝒞, 𝒟)` for every Π-closed 𝒟.

   For a SOGAT, `Cl(Σ)` is the Π-closure of Uemura's syntactic CwR, conservatively; with the
   reduction, every `Cl(Σ)` is the Π-closure of the syntactic CwR of a SOGAT. Against Π-closed
   targets the Π-closure changes nothing. Models land in DFib_𝒮, which is not Π-closed, and there
   it adds exactly the context extensions by function variables (`rem:hogat-models`), which a
   completion supplies. Π-closures of arbitrary CwRs are not needed; they should exist by Uemura's
   Prop. 5.3.3 (Π-closed CwRs are the objects local for one morphism between compact CwRs), not
   checked.

**Correction found while planning.** A morphism of CwRs out of `Cl(Σ)` sends the projections of the
empty context and of concatenated contexts to representable maps. So the targets of the universal
property must have identities and composites of representable maps representable; otherwise
`Cl(())` is not initial and `Env_{𝐄(𝒞)}(1)` is not 𝒞. Proposal: a standing assumption in §4.2, "we
consider only CwRs whose representable maps contain the identities and are closed under
composition", which DFib_𝒮, LCCCs and Uemura's `Cl(T)` satisfy; `def:pi-closed` stays as it is.
Uemura's Def. 3.2.1 does not require this. My reading is that his Cor. 4.8.13 uses it tacitly: the
projection of a context of length 2 is a composite, and that of the empty context an identity.

**B. The plan of the chapter.**

§4.1 HOGATs: done, unchanged.

§4.2 CwRs: done. Add the standing assumption; after `def:pi-closed` and its paragraph, the remark
on Uemura's universes (A.1) and the definition of a Π-closure (A.2).

§4.3 Environments: restructured from the current §4.3, with the same proofs.

- *Definition.* For a model 𝒟 of ToS^ω and an object G, an *environment* over G is a telescope of
  metavariable types and a *context* one of variable types; `Env_𝒟(G)` is the full subcategory of
  𝒟/G on the projections of environments, and a morphism is *representable* if it is isomorphic to
  the projection of a context. 𝒟 is *sort-generated* if every metavariable type is `Π_Δ(El(s))` or
  `Π_Δ(Id(l, r))` for a context Δ.
- **Proposition Env [adapts].** If 𝒟 is sort-generated, `Env_𝒟(G)` is a Π-closed CwR, with the
  limits and pushforwards of the current `prop:cl-cwr`(1)–(5). A morphism of sort-generated models
  F induces a morphism of CwRs `Env_𝒟(G) → Env_𝒟′(FG)`, and `g : G′ → G` one
  `Env_𝒟(G) → Env_𝒟(G′)`, by reindexing. The proofs are those of `prop:cl-cwr` and
  `prop:cl-pi-closed`, which use only `def:model` and `lem:telescope-pullback`, except (3), which
  now uses sort-generation. Π-closedness is the clause `P_v(Ty_v) → Ty_v`, the CwR counterpart of
  Lemma E. Preservation: the limits and pushforwards are built from reindexing, `Π`, `app`, `Id`.
- `lem:telescope-pullback` unchanged; `lem:pushforward` stated for any model, proof unchanged.
- *Definition.* `Syn` is sort-generated (`prop:syn-model`, `def:ctx-env`), and
  `Cl(Σ) := Env_Syn(Σ)`, unpacked with the judgement forms as in the current `def:cl`.
- `def:hogat-model` and `thm:hogat-initial` unchanged.

§4.4 The universal property: new.

- 𝐄(𝒞) and Lemma E. 𝐄(𝒞) is sort-generated, every small metavariable family being `El` of its
  classifying map, and `Env_{𝐄(𝒞)}(1) ≃ 𝒞` by the Yoneda lemma. Sizes as in the old text, with a
  second Grothendieck universe.
- **Theorem U (`Cl(Σ)` is the free Π-closed CwR on Σ).** Let 𝒞 be a Π-closed CwR, Σ.A a HOGAT whose
  last entry A has hypotheses Θ, and `w : Cl(Σ) → Cl(Σ.A)` the weakening.
  0. `CwR(Cl(()), 𝒞) ≃ 1`.
  1. If `A = [Θ]Type`, restriction along w and evaluation at the generic map
     `g_A : Θ.(x : A(id_Θ)) → Θ` give an equivalence
     `CwR(Cl(Σ.A), 𝒞) ≃ CwR(Cl(Σ), 𝒞) ×_{k(𝒞)} k(𝒞^→)`, the pullback being over evaluation at Θ
     and the codomain.
  2. If `A = [Θ]type`, the same holds with `k(R_𝒞)` in place of `k(𝒞^→)`.
  3. If `A = [Θ]B`, the same holds with the pairs of G and a section of `G(Θ.(x : B) → Θ)`.
  4. If `A = [Θ](l =_B r)`, restriction along w is fully faithful, with essential image the G with
     `G(l) = G(r)`.

  In words: `Cl(Σ.A)` is obtained from `Cl(Σ)` by freely adjoining, among Π-closed CwRs, an object
  over Θ, a representable map over Θ, a section, or an equation. This is Uemura's list after his
  Thm. 4.8.18 with "CwR" replaced by "Π-closed CwR".

  *Existence* **[sketch, formal]**: by Lemma E and `thm:initiality`, a point φ of ⟦Σ⟧ in 𝐄(𝒞)
  gives `φ_* : Cl(Σ) = Env_Syn(Σ) → Env_{𝐄(𝒞)}(⟦Σ⟧) → Env_{𝐄(𝒞)}(1) ≃ 𝒞`, by Proposition Env for
  the interpretation and for reindexing along φ; extending φ by A is the datum on the right.
  *Uniqueness* **[sketch; the technical core of the chapter]**: generation. Every environment is
  an iterated extension by `Π_Δ(El(S(t)))` or `Π_Δ(Id(l, r))`, which in `Cl(Σ)` is a pushforward
  along a context of a pullback of a generic map along an instantiation, or of an equaliser; every
  instantiation is built from generic sections and evaluation maps. The comparison isomorphisms
  are defined along these presentations, by induction on environments and instantiations. Needs
  P3.
- **Corollary (models through presheaves).** Presheaves on 𝒮 with all maps representable form a
  Π-closed CwR, and `DFib_𝒮 → Psh(𝒮)` is a morphism of CwRs. So a model of Σ with base 𝒮 is an
  interpretation of Σ in presheaves on 𝒮 that sends every context of Σ to a representable map,
  that is, 𝒮 has context extension by every variable type of Σ. This replaces
  `rem:hogat-models`. No concrete models of the examples ("I don't want to spell out models
  concretely").

§4.5 Second-order theories and the Π-closure: new. For Σ of order ≤ 2, `Cl₀(Σ) ⊆ Cl(Σ)` is the full
sub-CwR on the environments of rank ≤ 1, with the projections of contexts of rank 0 as
representable maps. It is closed under the limits and pushforwards of Proposition Env, and it
contains the slot data, since the hypotheses of an entry of rank ≤ 2 have rank ≤ 1.

- **Theorem C.** Let Σ have order ≤ 2.
  1. *Adequacy.* `Cl₀(Σ)` has Uemura's universal property (his list, for every CwR), so
     `Cl₀(Σ) ≃ Cl_U(Σ)`, his syntactic CwR of Σ read as a SOGAT.
  2. *Π-closure, conservatively.* The inclusion `η : Cl₀(Σ) → Cl(Σ)` is a Π-closure, and it is
     fully faithful.
  3. *Models.* Restriction along η sends models of Σ to Uemura's models of Σ on the same base,
     faithfully on morphisms and fully faithfully on 2-morphisms. Up to equivalence, its image
     consists of the models whose base has context extension by function variables and of the
     morphisms that preserve these extensions.
  4. *Completion.* Every Uemura model ℳ over 𝒮 maps to the restriction of a model ℳ̂ of Σ, by a
     morphism that is fully faithful on bases and bijective on elements. The base of ℳ̂ is the
     closure of the representables in presheaves on 𝒮 under the missing context extensions.
  5. *Syntax.* The two initial models agree on contexts of rank 0: there they have the same terms
     and the same equations.

  Proofs **[sketch]**. (1) Existence goes through the Yoneda embedding `y : 𝒞 → Psh(𝒞)`, a fully
  faithful morphism into a Π-closed CwR: Theorem U gives `G : Cl(Σ) → Psh(𝒞)`, whose restriction
  to `Cl₀(Σ)` lands in the image of y, since that image is closed under finite limits and under
  pushforward along y of representable maps. Uniqueness is the generation of Theorem U,
  restricted. Adequacy is then formal from Uemura's Thm. 4.8.18. (2) Formal from Theorem U and
  (1): the two lists have the same clauses, and η matches the generic data. Full faithfulness holds
  by definition; its content is (1). (3) The corollary of §4.4 for both sides, and (2): a Uemura
  model extends uniquely to `Cl(Σ) → Psh(𝒮)`, which is a model iff it sends the function contexts
  to representable maps. (4) As the old Theorem 2(4), §6.5. (5) From (2) and `thm:hogat-initial`.

§4.6 Reduction to second order: reframed.

- **Lemma N (naming).** Let Σ′ extend Σ by `F : [Φ]type` with `lam`, `app`, β and η naming a
  variable type `[Δ]K` over Σ.Φ (as in §6.6). Then the weakening `Cl(Σ) → Cl(Σ′)` is an
  equivalence. Proof **[sketch]**: by Theorem U, extending an interpretation in a Π-closed 𝒞 to Σ′
  is choosing a representable map over `G(Φ)` with an isomorphism to the pushforward
  `G(Φ.(f : [Δ]K) → Φ)`, which is representable because 𝒞 is Π-closed: a contractible choice. So
  restriction along the weakening is an equivalence for every Π-closed 𝒞, and both CwRs are
  Π-closed. This is the place where the Π-closedness of the targets does the work, and it is the
  precise form of Uemura's Rem. 3.2.12.
- **Theorem R.** Naming the variable types that the slots of Σ bind, innermost first, gives a HOGAT
  Σ₂ of order ≤ 2 with `Cl(Σ) ≃ Cl(Σ₂)`. Hence `Cl(Σ) ≃ Cl_U(Σ₂)^Π`: every HOGAT presents the
  Π-closure of the syntactic CwR of a SOGAT, and `Mod(Σ) ≃ Mod(Σ₂)`.
- Optional (D8): the countable form with Σ^Π (§6.6), whose `Cl_U(Σ^Π)` is already Π-closed, so
  that our models of Σ are exactly Uemura's models of Σ^Π.

§4.7 Limits of the framework: optional (D10), as §6.7.

**What changes in the written text.** Before `def:pi-closed`: the standing assumption; after it,
the remark on Uemura's universes and the definition of a Π-closure. `def:cl` becomes the
definition of `Env_𝒟(G)` for every model, with `Cl(Σ) := Env_Syn(Σ)` and the current unpacking. The
bridge paragraph after `lem:telescope-pullback` gets shorter, environments and contexts being
defined once. `lem:pushforward` is stated for any model. `prop:cl-cwr` and `prop:cl-pi-closed`
become one proposition with the same proofs. `rem:hogat-models` becomes the corollary of §4.4 and
Theorem C(3). The chapter introduction states the two facts of A in two sentences.

**Order of work.**

- F3a: P3, the full generation for applications, in Chapter 2 §2.4.3. D3 said "only if Chapter 4
  needs it", and Theorem U needs it. Proposed: proved by minimality, as `prop:sorts-of-type`.
- F3b: §4.2–§4.3 restructured.
- F3c: §4.4.
- F4: §4.5.
- F5: §4.6.
- F6: §4.7, if wanted.

Each part is written in a scratch copy, built and checked, then followed by a consistency pass.

**Obligations.** For Chapter 4 these replace rows 4–11 of §7.

| Statement | Mark | Remark |
|---|---|---|
| Proposition Env | adapts | the proofs of `prop:cl-cwr` and `prop:cl-pi-closed` |
| Lemma E, `Env_{𝐄(𝒞)}(1) ≃ 𝒞` | sketch | the old `lem:presheaf-model` |
| Theorem U, existence | sketch | formal from Lemma E, Proposition Env and `thm:initiality` |
| Theorem U, uniqueness (generation) | sketch | the technical core; needs P3 |
| P3 | sketch | Chapter 2 |
| Theorem C(1) | sketch | through presheaves on 𝒞 |
| Theorem C(2), (5) | formal | from Theorem U and C(1) |
| Theorem C(3), (4) | sketch | |
| Lemma N, Theorem R | sketch | from Theorem U |

**Open, for the user.**

- (a) Where P3 goes: Chapter 2 by minimality (recommended), or a corollary of Chapter 3.
- (b) Names: `Env_𝒟(G)`, "sort-generated", Theorems U, C, R.
- (c) The standing assumption on representable maps, above.

### 6.1 Categories with representable maps

Recalled without proof **[cited]**: a CwR and its morphisms (Def. 3.2.1); a type theory is a small
CwR (3.2.3); a model of a type theory 𝒯 is a category S with a terminal object and a morphism of
CwRs 𝒯 → DFib_S (3.2.4); morphisms of models (3.2.5); the initial model I(𝒯), whose base category
is the full subcategory 𝒯_r of the objects with a representable map to the terminal object, with
I(𝒯)(y) = 𝒯_r/y (Def. 5.4.2, Thm. 5.4.4); 𝒞/x is 𝒞 with a freely adjoined global section of x
(Prop. 5.3.2); every small CwR is the syntactic CwR of a SOGAT (§4.8.4).

**Definition (D5).** A CwR is *Π-closed* if the pushforward of a representable map along a
representable map is representable.

Examples: a locally cartesian closed category with all maps representable; presheaves with all
maps representable; DFib_S when S is locally cartesian closed. DFib_S is not Π-closed in general
(Rem. 3.2.11).

Why the property appears. It is not an extra axiom; it is what a variable type with binders means
in a CwR.

1. Binding is pushforward: for a metavariable `h : [Δ]K` of an environment Φ, the object
   `Φ.(h : [Δ]K)` is the pushforward of `Φ.Δ.(k : K) → Φ.Δ` along the projection `Φ.Δ → Φ`.
2. A CwR has pushforwards along representable maps only, and morphisms of CwRs, hence models,
   preserve only those. So the projection of every context must be a representable map.
3. If Δ contains a function variable `f : [x : A]B`, its projection `Φ.(f : [x : A]B) → Φ` is
   itself the pushforward of `Φ.(x : A).(y : B) → Φ.(x : A)` along `Φ.(x : A) → Φ`, two
   representable maps. By 2 it must be representable.

With first-order variables only, step 3 does not occur, which is why Uemura can leave the property
out. That all such pushforwards are representable in `Cl(Σ)`, and not only those a given theory
binds, is the decision that every telescope of variable types is a context.

**Lemma 6.1 (the image of a Π-closed CwR).** Let 𝒯 be Π-closed and F : 𝒯 → 𝒞 a morphism of CwRs.
The pullbacks of the maps F(u), for u representable in 𝒯, form a class R_F of representable maps
of 𝒞 that is stable under pullback and closed under composition and under pushforward along its
members. Hence F is a morphism into the Π-closed CwR (𝒞, R_F). **[sketch]**: a pushforward of a
pullback of F(g) along a pullback of F(f) is a pullback of F applied to the generic such
pushforward, which lives over the polynomial object of f and is representable in 𝒯.

So nothing is lost by stating universal properties for Π-closed targets.

### 6.2 Theories and their syntactic categories

Kept from the current §4.1, adapted to the new framework: signatures, the contextual slice
`Syn//Σ`, the classifying property of the slice (`prop:classifying`), morphisms of signatures.

**Definitions.**

- A *theory* is a signature Σ: an object of `Syn`. Its slots are sort slots `[Φ]Type` and
  `[Φ]type`, element slots `[Φ]K`, and axioms `[Φ](l =_K r)`.
- An *environment* over Σ is a telescope over Σ of `M`-types of `Syn`; a *context* over an
  environment Φ is a telescope over Σ.Φ of `V`-types. By L2 and P1 these are the derived forms of
  §4.2.
- `Cl(Σ)` is the full subcategory of `Syn//Σ` on the environments. A morphism Φ → Ψ is an
  instantiation of Ψ over Σ.Φ up to judgemental equality. A map is *representable* if it is
  isomorphic to a projection `Φ.Δ → Φ` of a context.
- Rank and order: a variable type `[Δ]K` has rank 0 if Δ is empty and otherwise one more than the
  largest rank in Δ. Σ has *order 1* if its slots bind no variables, and *order n + 2* if the
  variables they bind have rank at most n. Order 1 is the generalised algebraic theories, order 2
  the second-order ones.

**Proposition 6.2.** `Cl(Σ)` is a small Π-closed CwR. The terminal object is the empty
environment; the pullback of `Φ.Ψ → Φ` along `t : Φ′ → Φ` is `Φ′.Ψ[t]`; the equaliser of two
instantiations is the extension by the equations between their components; the pushforward of
`Φ.Δ.Ψ → Φ.Δ` along `Φ.Δ → Φ` is `Φ.[Δ]Ψ`, where `[Δ]Ψ` prepends Δ to every entry of Ψ; and
`[Δ]Ψ` is a context if Ψ is. **[sketch]**: the counterpart of Uemura's Prop. 4.8.4, with the
canonical forms of §5.3.

**Proposition 6.3.** A morphism Σ′ → Σ of `Syn` induces a morphism of CwRs `Cl(Σ) → Cl(Σ′)` by
base change, so isomorphic signatures have equivalent syntactic categories. For an environment Φ
over Σ, `Cl(Σ.Φ) ≃ Cl(Σ)/Φ`. **[sketch]**

### 6.3 The universal property

For a CwR 𝒞 write k(𝒞) for its groupoid of objects, k(𝒞^→) for that of its maps, k(R_𝒞) for that
of its representable maps.

**Theorem 1 (`Cl(Σ)` is freely generated by the slots).** Let Σ.A be a theory with last slot
`A = [Φ]C`, let `w : Cl(Σ) → Cl(Σ.A)` be the weakening, and let 𝒞 be a Π-closed CwR.

1. `Cl(())` is the terminal category, and it is the initial CwR.
2. If `C = Type`, the square formed by restriction along w, evaluation at Φ, evaluation at the
   generic sort `wΦ.(X : A(Φ)) → wΦ` and the codomain functor is a pullback of groupoids:

       CwR(Cl(Σ.A), 𝒞)  ≃  CwR(Cl(Σ), 𝒞) ×_{k(𝒞)} k(𝒞^→).

3. If `C = type`, the same holds with k(R_𝒞) in place of k(𝒞^→).
4. If `C = K` is a sort expression, `CwR(Cl(Σ.A), 𝒞)` is the groupoid of pairs of an
   `F ∈ CwR(Cl(Σ), 𝒞)` and a section of `F(Φ.(X : K) → Φ)`.
5. If `C = (l =_K r)`, restriction along w is fully faithful, and its essential image consists of
   the F with `F(l) = F(r)`.

So a morphism of CwRs `Cl(Σ) → 𝒞` is the same as an *interpretation* of Σ in 𝒞: a map for every
sort slot, representable for the slots in `type`, a section for every element slot, such that the
axioms hold. By Lemma 6.1, for a CwR 𝒞 that is not Π-closed, such a morphism is an interpretation
in which, in addition, every context is interpreted by a representable map.

At order 2, with `Cl₀` of §6.5 in place of `Cl` and arbitrary CwRs as targets, this is the
counterpart of Uemura's Thm. 4.8.18, in the form of the list that follows his Prop. 4.8.4.

**[sketch]** Proof in three parts.

- *The model of the framework of a CwR.* For a small Π-closed 𝒞, presheaves on 𝒞 form a model
  𝐄(𝒞) of the framework: `U` is Hofmann's split classifier of the maps of 𝒞, `U_r` that of the
  representable maps, `M` the families whose fibres over representables are maps of 𝒞, `V` those
  whose fibres are representable maps of 𝒞, `Π` and `Id` those of presheaves. Its telescopes of `M`-types over the terminal
  object form a category equivalent to 𝒞. This adapts `lem:presheaf-model`.
- *Existence.* By Theorem 0 and `prop:classifying`, a global element of the interpretation of Σ
  in 𝐄(𝒞) is a morphism of models `Syn//Σ → 𝐄(𝒞)`. It preserves `M` and `V`, so it restricts to
  a morphism of CwRs `Cl(Σ) → 𝒞`. Extending a global element by one slot is the datum named in
  the corresponding case of the theorem, after a choice of splitting.
- *Generation.* Every environment over Σ.A is obtained from the image of w and the new slot by
  finite limits and pushforwards along representable maps, and every instantiation by the
  corresponding operations on maps. This is an induction on canonical forms, with P3; it is the
  one place of the chapter where raw syntax is inspected. It gives full faithfulness, and that
  every morphism of CwRs out of `Cl(Σ)` arises from a global element.

### 6.4 Models and initiality

**Definition.** A *model* of a theory Σ is a model of the type theory `Cl(Σ)`, and a morphism of
models is a morphism of such models.

**Theorem (Uemura, Thm. 5.4.4) [cited].** The model I(Cl(Σ)) is initial. Its base category
consists of the contexts over Σ and their substitutions, and its value at an environment Φ is the
presheaf of instantiations of Φ. This is the syntax of Σ, with contexts of all ranks.

**Corollary (models, concretely).** By Theorem 1 and Lemma 6.1, a model of Σ over S is an
interpretation of Σ in discrete fibrations over S such that every context is interpreted by a
representable map: S has context extension by variables of every variable type.

Uemura's theories over a type theory and his equivalence with democratic models (Thm. 5.1.8)
apply as they stand.

Examples, to be worked out: monoids (order 1); dependent type theory, with and without Π-types
(order 2); the untyped λ-calculus with `tm : type` (order 2); the eliminator of W-types without
Π-types, which binds function variables (order 3; cf. Rem. 3.2.12).

A family of every order, proposed to the user on 2026-11-27: n-th order logic. With `i : type`,
`o : type`, `prf : [φ : o] type` and the relational types `P₀ := i`, `P_{k+1} := [X : P_k] o`, the
quantifier `all_n : [φ : [X : P_{n-1}] o] o` binds a variable of rank n − 1, so n-th order logic
has order n + 1 (first-order logic is a SOGAT). Its elimination rule
`all₂E : [φ : [X : [x : i] o] o, ψ : [x : i] o, p : prf(all₂(φ))] prf(φ(ψ))` is full comprehension,
obtained as substitution. It needs `o : type`. Theorem 3 specialises to the many-sorted
presentation: naming `[x : i] o` by a sort of sets with comprehension terms (lam), membership
(app), β and η gives a SOGAT; naming all relational types gives Church's simple type theory. A
second family: trees branching over an iterated function space, in a type theory without Π-types.

Why these theories are well formed ("positive" in the old vocabulary), as explained to the user:
the universes occur only as conclusions of the three sort slots, so no sort is assumed; and each
`P_k` is a variable type by induction on k, since `i : type`, `o : type` and the hypothesis of
`P_{k+1}` is a variable context. The occurrences of `o` to the left of the binders are harmless
because a bound variable of a representable type is context extension in a model, not a function
space; this is also why the models are of Henkin kind. With `o : Type` the type `P₁` is not a
variable type and `all₂` is rejected; a quantifier over sorts, `[φ : [A : Type] o] o`, is rejected
because it assumes a sort.

### 6.5 Second-order theories and conservativity

Call a variable type *first-order* if its rank is 0. For a theory Σ of order at most 2 let
`Cl₀(Σ)` be the full subcategory of `Cl(Σ)` on the environments that bind only first-order
variables, with the maps isomorphic to projections of first-order contexts as representable maps,
and `i : Cl₀(Σ) → Cl(Σ)` the inclusion.

**Theorem 2 (conservativity).** Let Σ have order at most 2.

1. `Cl₀(Σ)` is a CwR, and i is fully faithful and preserves finite limits, representable maps and
   pushforwards along them. It does not reflect representable maps: `Φ.(f : [x : A]B) → Φ` is
   representable in `Cl(Σ)` only.
2. For every Π-closed CwR 𝒞, restriction along i is an equivalence
   `CwR(Cl(Σ), 𝒞) ≃ CwR(Cl₀(Σ), 𝒞)`. So i exhibits `Cl(Σ)` as the Π-closure of `Cl₀(Σ)`.
3. If ℳ is a model of `Cl(Σ)`, then ℳ ∘ i is a model of `Cl₀(Σ)` with the same base category.
4. For every model ℳ of `Cl₀(Σ)` there are a model ℳ̂ of `Cl(Σ)` and a morphism of models
   `e : ℳ → ℳ̂ ∘ i` whose functor on base categories is fully faithful and whose components
   `ℳ(X)(I) → ℳ̂(iX)(eI)` are bijections.
5. The initial model of `Cl₀(Σ)` is the restriction of the initial model of `Cl(Σ)`: over a
   first-order context the two have the same terms and the same equations.

**[sketch]** (1) is read off Proposition 6.2. (2) is Theorem 1 for both categories; the
generation part for `Cl₀(Σ)` is the same induction restricted to first-order environments. (5)
follows from (1) and the description of the initial model. For (4): by (2), ℳ extends to a
morphism N from `Cl(Σ)` to presheaves on the base S with all maps representable. Let Ŝ be the
least full subcategory of presheaves on S that contains the representables and is closed under
pullbacks of the maps N(p), p a context projection. Then ℳ̂(Φ)(X) := Hom(X, N(Φ)) for X in Ŝ is a
model over Ŝ, because the right Kan extension along a fully faithful functor preserves limits and
pushforwards.

**Adequacy (D9).** Claim: `Cl₀(Σ)` is equivalent to Uemura's `Cl` of Σ read as a SOGAT. The two
categories are free on the same generators, by Theorem 1 and by his Thm. 4.8.18, so the proof
would be an induction on the signature that matches environments on the two sides. Not done. The
results above do not depend on it: Uemura's general theory applies to `Cl₀(Σ)` because it is a
small CwR.

### 6.6 Reduction to second order

**Lemma 6.4 (naming a function type).** Let Φ be an environment over Σ and `[Δ]K` a variable
type over Φ. Let Σ′ extend Σ by

    F    : [Φ] type
    lam  : [Φ, f : [Δ]K] F(Φ)
    app  : [Φ, g : F(Φ), Δ] K
    β    : [Φ, f : [Δ]K, Δ]  app(Φ, lam(Φ, f), Δ) =_K f(Δ)
    η    : [Φ, g : F(Φ)]     lam(Φ, {Δ} app(Φ, g, Δ)) =_{F(Φ)} g.

Then the weakening `Cl(Σ) → Cl(Σ′)` is an equivalence of categories under which representable
maps correspond. **[sketch]**: by Theorem 1 there is a morphism back, sending F to the
representable map `Φ.(f : [Δ]K) → Φ`, and the two composites are isomorphic to identities by the
uniqueness in Theorem 1.

**Theorem 3 (reduction to second order).** Let Σ be a theory.

1. *Finite form.* Naming the types of the variables that the slots of Σ bind, innermost first,
   gives a finite extension of Σ that is isomorphic in `Syn` to a signature Σ₂ of order at most
   2, and `Cl(Σ) ≃ Cl(Σ₂)` as CwRs.
2. *Countable form.* Let Σ^Π add to Σ₂ a function sort
   `Fun_{P,Q} : [φ : Φ_P, ψ : [x : P(φ)]Φ_Q] type` with `lam`, `app`, β, η for all `P`, `Q` among
   the sort slots in `type` and, recursively, the function sorts. Then Σ^Π has order at most 2
   and countably many slots, `Cl₀(Σ^Π)` is Π-closed, and

       Cl(Σ) ≃ Cl(Σ^Π) ≃ Cl₀(Σ^Π)

   as CwRs. Hence the models of Σ and the models of the second-order theory Σ^Π in Uemura's sense
   form equivalent (2,1)-categories, and the initial models correspond.
3. *Abstract form* **[cited]**. `Cl(Σ)` is a small CwR, so it is equivalent to the syntactic CwR
   of a SOGAT by Uemura's §4.8.4.

**[sketch]** (1) is Lemma 6.4 finitely often and Proposition 6.3. (2): the first equivalence is
Lemma 6.4 along a chain; for the second, with all function sorts present the pushforward of a
first-order context along a first-order context is isomorphic to a first-order context, so
`Cl₀(Σ^Π)` is Π-closed and Theorem 2(2) makes i an equivalence. (2) needs signatures with
countably many slots (D8); (1) and (3) do not.

Read together with Theorem 2, for Σ of order at most 2:

    Cl₀(Σ)  ↪  Cl(Σ)  ≃  Cl₀(Σ^Π).

Our semantics of a SOGAT is Uemura's semantics of the same SOGAT with function sorts added, and
that extension is conservative. The two semantics agree exactly when the SOGAT already has
function sorts, as dependent type theory with Π-types does.

### 6.7 Limits of the framework

A section with examples, not a theorem (D10).

- Binding a variable is a pushforward along its type, and a CwR has pushforwards along
  representable maps only. So a bound variable must have a representable type, and closure of the
  representable maps under pushforward is the most that can be asked.
- A sort variable would need an object of sorts. Example: `(B : Type, w : [X : Type]B)`.
- Arbitrary pushforwards are excluded for the reason Uemura gives in Rem. 3.2.12.
- Examples from the earlier analysis: the natural numbers with a non-numeral constant; the
  λ-calculus with a non-representable sort of terms; the signature
  `(A : Type, φ : [H : [X : Type]X, a, b : A] a =_A b)`, which no property of presheaf models
  separates from `(A : Type)`.

---

### 6.8 Positioning, as discussed with the user on 2026-11-27

*What a positive theory is, conceptually.* Every rule is an operation on terms with free
variables and on nothing else. A premise is an element in a context extended by bound variables;
a bound variable is a generic element (one more unknown), which needs its type to be
representable; a function variable is a generic function. A rule never ranges over all sorts
(an assumed sort) nor over all elements of a non-representable sort (a function space). Hence
the syntax satisfies its own rules and is the initial model.

*Natural non-positive example of rank 3.* Countably branching trees with the induction principle
for an arbitrary family of sorts:
`Ord : Type`, `zero : Ord`, `lim : [f : [n : N] Ord] Ord`,
`rec : [C : [a : Ord] Type, z : C(zero), l : [f : [n : N] Ord, h : [n : N] C(f(n))] C(lim(f)), a : Ord] C(a)`.
It assumes a family of sorts, and it binds `f`, `h` whose types do not end in a sort of `type`.
The positive version lives inside a type theory (`C : [a : tm(Ord)] ty`, `f : [n : tm(N)] tm(Ord)`)
and still has rank 3. Second way to fail: `all₂` with `o : Type`.

*Why only second order so far* (for the introduction and related work).
1. No need in practice: Uemura, Rem. 3.2.12, "variable binding in a type theory only occurs at
   the 'first-order' level", and higher-order binding "can be performed by a combination of
   first-order variable binding and Π-types".
2. The established models do not support it: Rem. 3.2.11, closure of representable maps under
   pushforward "fails in DFib_C unless the base category C is locally cartesian closed". With
   higher-rank variables a natural model is no longer automatically a model; frameworks were
   built to recover the established notions without adequacy theorems (Rem. 4.1.1).
3. Nothing is gained semantically: every positive theory is equivalent to a second-order one
   (Theorem 3); Abel 2001 proves an instance for λμ.
4. The known way to get more was all pushforwards (LF, Gratzer–Sterling), at the price Uemura
   names in Rem. 3.2.12 (models no longer compactly generated).
So the contribution is not a new well-behaved class that was overlooked, but a direct syntax of
every rank for the same semantic class, with the exact relation to second order (Theorems 2, 3).

*Smallest example of a model without function contexts* (explained to the user; candidate for
§6.5). Σ = (`A : type`). In its syntactic model with first-order contexts, the context of length m
has exactly m terms of `A`, and a substitution from m into a context of length k is one of m^k
tuples. A context for a function variable `f : [x : A] A` would need m + 1 substitutions from m
(the m variables and the bound one), and m^k = m + 1 has no solution for all m. In `Cl(Σ)` that
context exists. So a rule binding a function variable has no reading "term in an extended
context" in such a model; the alternative reading, a function on all semantic elements, is the
presheaf exponential by a non-representable object, which contains exotic members and is not
preserved by morphisms of models (compare Hofmann's analysis of higher-order abstract syntax,
to be checked before citing).

*Kaposi–Xie against Uemura* (the user asked on 2026-11-27 why Kaposi and Xie translate SOGATs to
GATs while Uemura and we give semantics directly). Same models, two routes. A second-order model
(binders as functions, no contexts) has "no meaningful notion of homomorphism" (Kaposi–Xie, FSCD
2024), so both use first-order models, with explicit contexts. Kaposi and Xie obtain them by a
translation of signatures into GAT signatures and take algebras of the result; Uemura defines a
model as a category of contexts with a structure-preserving functor from the syntactic category
to presheaves over it, and the GAT-like description appears on unfolding. We follow Uemura: no
translation is needed to define models or to prove initiality; the first-order description of
the models of a given theory is the corollary of Theorem 1 in §6.4. A uniform translation of a
theory of any rank to the GAT of its models is not planned. Not checked: whether Kaposi and Xie
prove that their models agree with Uemura's.

*For decision D7.* Without proposition symbols and hypotheses in contexts, cubical type theory,
Uemura's motivating case for hypotheses (his Def. 4.3.3), is not directly a theory of the
framework.

---

## 7. Obligations

| # | Statement | Mark | Remark |
|---|---|---|---|
| 1 | L2, P1, P2 | done | step D, 2026-11-29: Lemma 2.76, Proposition 2.77, Corollary 2.78, Proposition 2.79 |
| 2 | P3, generation for terms | done | Pass 1 of `chapter4-plan.md`, 2026-12-01: Proposition 2.81 `prop:generation`, full proof in the text; the head form is now its Corollary 2.82 (`prop:sorts-of-type`, label kept) |
| 3 | Theorem 0 | adapts | step E; long but mechanical |
| 4 | Proposition 6.2, 6.3 | sketch | step F2 |
| 5 | The model 𝐄(𝒞) | sketch | strictness through Hofmann's splitting |
| 6 | Theorem 1, generation | sketch | the main technical work of Chapter 4 |
| 7 | Lemma 6.1 | sketch | short |
| 8 | Theorem 2(4), completion | sketch | short once Theorem 1 is available |
| 9 | Lemma 6.4, Theorem 3(1) | sketch | from Theorem 1 |
| 10 | Theorem 3(2) | sketch | needs D8 |
| 11 | Adequacy | not done | optional (D9) |

Theorem 1 is the critical item: Theorems 2 and 3 and the concrete description of models all rest
on it.

*2026-11-30:* for Chapter 4, rows 4–11 are superseded by the obligations table of §6.0, where
Theorem U plays the role of Theorem 1 and Theorems C and R those of Theorems 2 and 3.

---

## 8. Labels: what becomes of the current text

| Current | Fate |
|---|---|
| `sec:tos-raw`, `def:kinds` … `prop:tos-raw` | in the text; `def:hypothetical` and `def:entry-action` to be edited |
| `sec:tos-rules`, `fig:tos`, `def:tos` | cut; rewritten at step C |
| `lem:lifting` | restored at step D |
| `prop:inversion` | restated at step D, proof adapted |
| `fig:tos-admissible`, `prop:tos-admissible`, `rem:app` | restored at step D with small changes |
| `lem:ctx-env`, `cor:entries`, `prop:sorts-of-type` | new at step D |
| Chapter 3, all labels | cut; restored with the changes of §5.3 |
| `def:signature`, `ex:lambda` | cut; restored, with `tm : type` in the example |
| `def:contextual-slice` … `lem:signature-morphisms` | cut; restored |
| `lem:presheaf-model` | cut; becomes the model 𝐄(𝒞) of §6.3 |
| `def:theory` … `ex:models` (§4.2 of the chapter) | cut; not restored, replaced by §6.2–§6.7 |
