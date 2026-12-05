# Referee report: "Higher-rank syntax"

Dissertation draft compiled 3 December 2026, 109 pages, four chapters. Numbers in brackets are the printed ones.

**Provenance.** This report was prepared by Claude, an AI system, at the request of the person who commissioned it. It is not the report of an appointed examiner. Its assessments come from reviewer instances that were given only the compiled dissertation and the published literature; working notes, plans and earlier assessments were withheld from them. Their run was cut short, so coverage is uneven: section 9 says what was and was not checked, and should be read before relying on any other section.

## 1. What the dissertation does

- **Chapter 1.** One raw syntax of β-normal, η-long expressions over tree-shaped arities, with a single simultaneous hereditary substitution that covers substitution of variables, instantiation of metavariables and transformation of signatures. Results: a relative monad [Thm 1.16], the substitution lemma [Lem 1.20], an isomorphism with simply typed λ-terms modulo βη [Prop 1.25].
- **Chapter 2.** Judgement layers on the raw natural model of a relative monad are characterised as saturated subquotients [Prop 2.55]. The framework ToS^ω is defined [Def 2.75], with inversion, generation and injectivity of sorts [Props 2.77, 2.81, 2.83].
- **Chapter 3.** Models of ToS^ω [Def 3.1]; its syntax is the initial model [Thm 3.12].
- **Chapter 4.** A higher-order generalised algebraic theory (HOGAT) is a context of ToS^ω [Def 4.1]. Each has a Π-closed syntactic category with representable maps, Cl(Σ) [Props 4.31, 4.32]; its models are Uemura's models of Cl(Σ) [Def 4.36]. Main theorems: Cl(Σ) is freely generated among Π-closed such categories [Thm 4.39]; at order 2 the second-order part is freely generated among all of them, is equivalent to Uemura's syntactic category, and has Cl(Σ) as its Π-closure [Thm 4.50, Cors 4.52, 4.55, Prop 4.56]; every HOGAT reduces to one of order 2 [Thm 4.59, Cor 4.60].

## 2. Assessment

The mathematics is serious and largely original in execution: a framework with binders of every order, an explicit Π-closed syntactic category, a universal property, and an exact comparison with Uemura's second-order theories. Novelty is uneven.

- **Reformulations, with credit given.** Thm 1.16 and Lem 1.20 restate, in nameless simultaneous form and as a relative monad, what Adams (2008) has for his lambda-free framework. Prop 2.55 generalises Voevodsky's Prop. 6.11 (2014) to natural models with shapes and equations.
- **New.** ToS^ω as a system with the Type/type stratification at all orders, and its metatheory; Thm 4.39; Cors 4.52 and 4.55 in this form.
- **A known idea made a theorem.** Thm 4.59 is the precise form of Uemura's Remark 3.2.12, that higher-order binding can be had from first-order binding and Π-types.
- **By citation.** Thm 4.37 is Uemura's Thm 5.4.4 applied to Cl(Σ).

## 3. Does it go beyond second-order theories?

The committee will ask this, and the text does not answer it in one place.

**The received view.** Kaposi and Xie (FSCD 2024, §1) say a second-order theory "allows second-order (but not general higher-order) operations" and that "there is no meaningful notion of homomorphism of second-order models" without a first-order translation. Uemura (thesis, Rem. 3.2.12) says "we do not need higher-order variable binding" and that with arbitrary pushforwards "functors preserving pushforwards need not form a compactly generated category".

**What the dissertation does.** It allows variables to bind variables to any depth, but only at types built from sorts declared bindable [Def 2.72]. It keeps Uemura's definition of model unchanged. Both obstructions are therefore avoided, not overcome: pushforwards exist only along representable maps, and everything bound is representable. The price is that the base category of every model must have context extension by variables of every such type [Rem 4.38].

**Its own verdict.** "Orders above 2 are a matter of presentation" (opening of §4.6). By Cor 4.60 the categories Cl(Σ) are exactly the Π-closures of the syntactic categories of finite second-order theories without proposition symbols. The result sharpens the view that second order suffices; it does not refute it.

## 4. Major concerns

1. **It is the technical core of a dissertation, not a finished one.** There is no abstract, introduction, statement of contributions, related-work discussion, conclusion or list of open problems. Chapter 1 refers to "the introduction" (§1.3.1), which does not exist.

2. **The main theorems rest on sketched proofs.** Sketches only: Prop 3.11, Lem 4.42, Prop 4.45, Lem 4.54, Prop 4.56, Lem 4.58. Hence Thm 3.12 rests on a sketch, and so does every main theorem of Chapter 4 except Thm 4.37: Thm 4.39 (through 3.12, 4.42, 4.45), 4.50, 4.52, 4.55, 4.59, 4.60. Prop 2.59 is stated with no proof.

3. **Models are defined but not described.** Thm 4.39 quantifies over Π-closed targets. Models are functors into discrete fibrations, which the text itself says are not Π-closed unless the base is locally cartesian closed (§4.2). So the universal property does not describe a model by interpretations of the entries of the theory, as Uemura's Thm 4.8.18 does at second order. No model other than the initial one is exhibited at order 3 or above, and no first-order description of the models is given.

4. **At order 2 the semantics changes, and the text says so only in passing.** A model of Cl(Σ) restricts to a second-order model, "but not every model of Cl_so(Σ) arises so" (discussion after Cor 4.60, with Ex 4.53). Conservativity is proved for syntax, not for models.

5. **Positioning.**
   - Uemura's thesis, §4.8.4, shows that every category with representable maps is the syntactic category of some second-order theory, generally infinite. So every Cl(Σ) is already presented by a second-order theory; Cor 4.60 is the finite refinement. This is not mentioned.
   - Not cited: Arkor and McDermott on higher-order algebraic theories (the simply typed precedent for the hierarchy of orders); Garner (2009), who reformulates the higher-order elimination rule for dependent products in first-order terms, relevant to Ex 4.10; Joyal's π-clans, which appear to be the same condition as Def 4.17.
   - In the bibliography file but not cited in the text: Harper (2021), where a signature is a context and sorts are closed under dependent function sorts. Adams's typed framework is cited for raw syntax only.
   - Gratzer and Sterling are cited twice, never for their conservativity theorem, which Cor 4.52 parallels.
   - Ex 4.11 says Uemura and Gratzer–Sterling "motivate higher-order variable binding" by W-types. Uemura's remark uses the example to argue that such binding is not needed.

6. **The sketch of the interpretation (§3.3) has identifiable gaps.** Missing: precise definitions; the reindexing and η lemmas; the substitution lemma in the general form with prefix and depth, where the active block is typed by a semantic telescope. The displayed equation ⟦e[σ]⟧ = ⟦e⟧ at the substituted environment fails as written for a sort expression when a slot declared in Type is replaced by a sort of type: one side lies in the small universe, the other is its image under the inclusion.

7. **"The formalization" is invoked three times in Chapter 1 with no reference.** An audit of the accompanying repository found Lean source files named for the material of Chapter 1 (carrier, renaming, expressions, substitution, interchange, monad laws, syntax monad), with `sorry` occurring only in an examples file. They were not compiled for this report, and their statements were not compared with the chapter's. A search found no formalization of the comparison with the λ-calculus (§1.4). The Agda sources contain holes, postulates and termination pragmas. Whether the Lean sources beyond Chapter 1 match the current Chapters 2–4 was not assessed.

## 5. Smaller mathematical points

- Lem 2.60 is proved by "By associativity". It also needs the unit laws and the fact that the substitution induced by a renaming acts as that renaming. That fact is never stated: the induced substitution appears only where it is defined (§1.2). The proof of Thm 1.16 likewise leaves all weakenings implicit.
- "They are the generalised algebraic theories" (after Def 4.3) concerns presentations only; the models are indexed over a base category.
- "ToS^ω is conservative over Uemura's framework" (after Cor 4.55) is proved for finite theories without proposition symbols.

## 6. Questions for the author

1. Can a model of a HOGAT be described by interpretations of its entries? If not, say so; if so, prove it.
2. Is restriction from models of Cl(Σ) to second-order models fully faithful, and which second-order models lie in its image?
3. Is the inclusion of the second-order part an equivalence when the theory has Π-types [Ex 4.6]?
4. What fails for infinite theories and for proposition symbols?
5. Adams states that his metatheory holds only without equation declarations or without variables of order 2 or higher, an error having been found. Does Chapter 2 repair this, or avoid it by taking substitution and presupposition as primitive rules?
6. If Def 4.17 is Joyal's condition, the contexts of a HOGAT form a cartesian closed category. Is that so?

## 7. Minor and editorial

- Stray words "essentially algebraic theory" open the proof of Lem 2.8.
- The set of shapes is written three ways in Defs 2.58, 2.62 and Prop 2.59, and unkinded arities are used where kinded ones are meant.
- In the definition of the projection of a telescope (§2.4.1) the stated codomain is the domain.
- Chapter 1 writes "meta-variable", Chapters 2–4 "metavariable".
- Typos: "the the" (p. 3); "Intuitivelly" (twice); "respectivelly"; "is clearly bijection"; "binging arities"; "idenitfy"; "conlusion"; "defined as least typing".
- The title says "rank"; the word does not occur in the four chapters.

## 8. Recommendation

Acceptance only after major revision, on these conditions.

1. An introduction and conclusion that state the thesis as in section 3: what is added to second-order theories, under which restrictions, and how the syntactic categories and the models compare.
2. Full proofs, in the text or a referenced appendix, of Props 3.11, 4.45, 4.56 and Lems 4.42, 4.54, 4.58, and a proof of Prop 2.59.
3. A description of the models of a HOGAT in terms of its entries, or a statement that none is known, with one worked model that is not the syntax at order 3 or above.
4. A related-work discussion covering section 4, item 5.
5. A reference for the formalization, or its removal; a justification or change of the name and the title; editorial repair.

## 9. Coverage and limits

Four reviewers were started; a usage limit stopped three of them.

| Part | Status | What this report can claim |
|---|---|---|
| Overall assessment, novelty, literature | Completed | Sections 2, 3, 4 (items 1–5), 6 and 8. Proofs were read, not checked. |
| §2.4 and Chapter 3 | Interrupted after one full mathematical pass | On that pass the proofs of Lems 2.61, 2.64, 2.66, 2.71, 2.76, Props 2.77, 2.79, 2.81, 2.83, Cors 2.78, 2.82, Lems 3.4, 3.5, 3.7, Props 3.8, 3.9, Cor 3.10 were found correct, and Thm 3.12 correct given Prop 3.11. The planned second pass was not made. Source of section 4 item 6 and section 5, first point. |
| Chapter 1 and §2.1–2.3 | Interrupted before any verdict was recorded | Only the formalization audit (section 4, item 7). The proofs are not independently assessed. |
| Chapter 4, proof by proof | Interrupted before any verdict was recorded | Nothing. The correctness of the proofs of Chapter 4 is not independently assessed. |

Quotations from the literature are as recorded by the completed reviewer from sources it opened: Kaposi–Xie (FSCD 2024); Uemura's thesis; Gratzer–Sterling (arXiv 2012.10783); Arkor–McDermott and Arkor's thesis; Adams (arXiv 0804.1879); Harper (arXiv 2106.01484); Garner (arXiv 0803.4466, abstract only); Voevodsky (arXiv 1407.3394); Joyal (arXiv 1710.10238); Kaposi's lecture notes of September 2026. The compiler checked every statement about the dissertation's own text against the source, and did not re-open the literature. The remarks on Joyal and on question 3 are observations, not verified claims. Three searches for work of 2024–2026 on higher-order extensions of second-order theories found none, which is not evidence of absence.

## Annex: two items from an earlier, non-independent reading

These were found by the compiler before the independent review and were not raised by the reviewers.

- Ex 4.10 says `ap` has order 1. With its implicit hypothesis `B`, which binds a variable, it has order 2 by Def 4.3.
- The remark after Def 4.3 that the HOGATs of order 1 are the generalised algebraic theories needs every sort to be declared in `Type`. The theory with the single entry `A : type` has order 0, and its syntactic category already contains function contexts [Ex 4.53].
