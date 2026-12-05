# Revision plan for the dissertation (merged)

Written 2026-12-04. This is a step-by-step plan for the changes proposed to the dissertation. It
merges three sources and adds the revised proposal for the framework.

**Status: proposed. Nothing has been changed in any `.tex` file.** No item below is a go. Each
phase starts on the author's word, after the decisions of §1 that it depends on.

| Tag | Source |
|---|---|
| R | The structural review of the whole dissertation (chat, 2026-12-03/04; not recorded elsewhere) |
| F | The framework discussion of 2026-12-04 (§2 and §3 of this file) |
| RS n | `chapter4-restructuring-handoff.md`, change n (statements and proofs are there) |
| M x | `chapter4-models-handoff.md`, part or item x (statements and proofs are there) |
| S | Slips recorded on 2026-12-03 (memory `kaposi-altenkirch-presentation`) and in the review |
| C | Two recommendations on reading Cl(Σ) as a type theory (memory `cl-sigma-as-type-theory`) |

Each item says what changes, where, and why. An item marked **[math]** needs a proof that does not
exist yet; **[text]** is new or rewritten prose with known content; **[mech]** is mechanical.

Line numbers are valid for these checksums; otherwise locate by label.

    7432ca79a094a6998a07ffb2f5819c6c  chapters/raw-syntax.tex
    88811022133b46609c7d04c1ea91dc24  chapters/well-formed-syntax.tex
    f440610a9d3c576ed9cddc4d1b2d6d47  chapters/initiality.tex
    b8af3c8dfa7b3112b1f50204981bc98b  chapters/theories.tex
    721bc7572640a313f044b3c0c1985c23  notes/initiality-full.tex
    097ccc4d5ade6c0c1b6d52f9b9e759e3  notes/theories-full.tex

Uemura's thesis is cited by its item numbers, checked on 2026-12-04 in the text extracted from
`https://pure.uva.nl/ws/files/62028111/Thesis.pdf`.

---

## 1. Decisions to take first

| # | Decision | Recommendation | Revisits |
|---|---|---|---|
| Q1 | Three kinds {Type, type, term}; entries in three classes (variable ⊆ metavariable ⊆ all); the forms `ctx`/`env` stop being judgements; Incl-Tm and Incl-TmEq go | Yes | "contexts and environments as derived forms" and "type ⊆ Type" as a rule (2026-11-27) |
| Q2 | The canonical rules (Uemura's, with one application rule) become the definition of ToS^ω; the present rules become a corollary ("least typing closed under …") that Chapter 3 keeps using | Yes, after Phase 0 is verified | `def:tos` |
| Q3 | Scope of the comparison with Uemura: no proposition symbols, finitely many symbols. Infinitely many symbols: a remark, or an extension | Remark now | — |
| Q4 | `def:model` without the inclusion `i`: two universes, each with its decoding | Yes (forced by Q1) | option A of 2026-11-29 in this one point |
| Q5 | Split Chapter 2 into "Judgements" and "The framework ToS^ω"; optionally split Chapter 4 after §4.4. Needs `\include` lines in `dissertation.tex`, which only the author edits | Split Chapter 2; Chapter 4 optional | — |
| Q6 | Signatures and their examples (now §4.1) move to the framework chapter, right after the rules | Yes | RS target outline ("4.1 unchanged") |
| Q7 | Lemma E changes form: one presheaf model for every small CwR, and "the two classes can serve as levels iff 𝒟 is Π-closed" | Yes | Lemma E as approved 2026-11-30 |
| Q8 | Theorem 2 (`thm:free-so`): own proof shared with Theorem 1 (RS 3), or a citation of Uemura's Thm 4.8.18 after item 6.4 | Own proof, plus one remark | — |
| Q9 | Adequacy: by identity of the rules (item 6.4, needs Phase 0), or abstractly through the two universal properties (RS 5) | Identity of rules; RS 5 is the fallback | decision 12 of `chapter4-plan.md` |
| Q10 | Models section: placement, terms ("second-order model", "has function contexts"), which of C1–C6, which examples | Last section; C1, C2, C4, C5; C3 as faithfulness only unless its route is checked; five examples (items 7.5–7.9) | — |
| Q11 | The two remarks on "the formalization" in Chapter 1, and the title ("rank") | Author's call | — |
| Q12 | The notes files become appendices of the dissertation | Yes | "store the full proof somewhere" (2026-11-29) |
| Q13 | Keep as statements, or drop: `prop:rmnd-shaped`, `def:sub-model`/`lem:equaliser`/`prop:minimality` | Remark; keep `prop:minimality` with a short proof | strengthening of 2026-11-30 |
| Q14 | The untyped λ-calculus as a models example (it was removed from the examples of §4.1 on 2026-11-30); here it is the fragment tm, ap, λ, β of `ex:lambda-mu` | Yes | removal of 2026-11-30 |

---

## 2. The framework: what changes and why

### 2.1 Uemura's framework, as it is in the thesis

- **Expressions** (Def. 4.2.10): Expr_{Σ,μ}(γ, c) for a symbol signature Σ, a metavariable signature
  μ, a variable signature γ and a syntactic class c ∈ {Type, type, Prop, prop, term}. Constructors:
  var(x) of class term; mvar(X, f) of class term, with f a substitution; sym(S, I) of the class of
  S, with I an instantiation; coe_type, coe_prop; eq(K, a₁, a₂) of class Prop. Variables and
  metavariables always have class term. The coercions are not written (Notation 4.2.11).
- **Declarations** (Defs. 4.3.3–4.3.5): a context lists variables x : A with A a representable type
  expression (and hypotheses of representable propositions); an environment lists metavariables
  X : Γ → K with Γ a context and K a type expression (and assumptions Γ → P); a pretheory lists
  sort symbols S : Φ ⇒ c, term symbols S : Φ ⇒ K and axioms Φ ⇒ P. Declarations are unordered
  families; orderings come later (Defs. 4.5.1–4.5.3).
- **Judgements** (Def. 4.3.8, Rem. 4.3.9): only Γ → a : K and Γ → P, relative to a pretheory T and
  an environment Φ. There is no judgement "K is a type", on purpose, and no equality of types.
  Γ → f : Δ, Γ → I : Ψ and Γ → e ok are families of judgements ("pseudo-judgements",
  Notations 4.3.12–4.3.14).
- **Rules** (§4.3.3): Var, MVar, Sym; Hyp, Asm, Axiom; ≡-MVar, ≡-Sym; TypeConv, TypeConvEq,
  PropConv; Refl, Smtry, Trans. Presuppositions of the conclusion are premises (Rem. 4.3.16).
  Conversion is through equal instantiations of the same sort symbol. The substitution rules are
  "optional" and the thesis takes the version without them; they are admissible (Props. 4.4.5,
  4.4.7), as are instantiations (Props. 4.4.8, 4.4.9). No rule asks that T, Φ or Γ be well formed.
- **Contextual completeness** (Thm 4.4.13): a variable x : A and a metavariable X : () → A are
  interchangeable. The representable maps of Cl(T) are defined through this replacement Γ†
  (Def. 4.8.3).
- **SOGAT** (Def. 4.5.10): a well-ordered finitary pretheory; it may have infinitely many symbols.
  Cl(T) has the well-ordered finite environments as objects (Def. 4.8.1).

### 2.2 Why the proposal of 2026-12-03 was not a literal extension

That proposal (three kinds, levels in the grammar) makes the *declarations* of a second-order
signature coincide with Uemura's, and the expressions up to the unwritten coercion. It does not make
his framework a sub-framework, for these reasons:

1. **Judgement forms.** ToS^ω has four forms over arbitrary entries, universes that are types, and
   sorts that are their terms. He has two forms and treats everything else as families.
2. **Rules.** ToS^ω has substitution, congruence and weakening as closure conditions of a typing,
   and application is admissible. He has application as rules and substitution admissible. The two
   sets of derivable judgements agree only by a theorem, and the theorem is cut elimination,
   including equality.
3. **Zones.** His judgement is T, Φ ⊢ Γ → H with three kinds of names. ToS^ω has one context. The
   reading (T, Φ, Γ) ↦ Σ_T.Φ.Γ forgets the zone boundaries; it identifies exactly what Thm 4.4.13
   proves interchangeable.
4. **Well-formedness.** His rules do not presuppose that T, Φ, Γ are well formed; every judgement of
   ToS^ω presupposes ⊢ Γ.
5. **Order, names, size.** His declarations are named, unordered and possibly infinite.
6. **Propositions.** Agreed to be left out; we compare with his framework without proposition
   symbols. Then no context has hypotheses, and the only proposition expressions are equations.

### 2.3 The revised proposal

- **(F1) Kinds.** K = {Type, type, term}: his syntactic classes without Prop and prop. A sort
  expression is an expression of kind Type or type; a conclusion "B" accepts either. This is his
  coercion, unwritten as in his own notation.
- **(F2) Entries in three classes**, his three kinds of declaration:

      variable entries       V ::= [V*] B                 B a sort expression of kind type
      metavariable entries   N ::= [V*] B | [V*] (l =_B r)
      entries                A ::= [N*] c                 c ::= Type | type | B | l =_B r

  His framework is the case in which no variable entry has hypotheses. In his own terms the
  generalisation is: a context entry is x : Δ → A with Δ a context (he has Δ = () always), so that
  Defs. 4.3.3 and 4.3.4 merge for representable types, and contextual completeness holds by
  definition (V ⊆ N).
- **(F3) Canonical rules.** Two atomic judgement forms, his: Γ ⊢ a : B and Γ ⊢ a ≡ a′ : B, for
  expressions of kind term. Everything else is a derived form, a finite conjunction, in the style
  of `def:derived-forms`. Eight rule schemes, stated in §3.3. They are his rules with the three
  application rules merged into one.
- **(F4) The theorem.** On well-formed contexts the canonical judgements are closed under
  weakening, hereditary substitution and replacement of equal substitutions. Hence they form a
  typing, the least one closed under the present rules of ToS^ω (without Incl and without the
  environment premises). This is cut elimination for ToS^ω.
- **(F5) What the universes become.** In the canonical presentation "B : Type" is the derived form
  "B ok", as in his Rem. 4.3.9. In the typing presentation the universes stay types, which is what
  lets a signature be a context.

**What is then literally true** (item 3.11): for a finite pretheory T without proposition symbols,
a finite environment Φ and a finite context Γ, each listed so that an entry uses earlier names only,
T, Φ ⊢ Γ → H is derivable in his system iff Σ_T.Φ.Γ ⊢ H is derivable by the canonical rules,
because the rules are the same, one for one; and "well-ordered" (Defs. 4.5.1–4.5.3) is "⊢ Σ_T.Φ.Γ".
So a finite SOGAT without proposition symbols *is* a signature of order 2, and conversely.

**What stays different, and is said in one remark:** names against positions; his unordered and
infinite declarations; his proposition symbols; the zone boundaries.

### 2.4 How to obtain cut elimination

The proof is Uemura's §4.4.1–4.4.2 (which follows Bauer–Haselwarter–Lumsdaine), done once for all
orders. His Props. 4.4.5 and 4.4.8 (substitution, instantiation) become one statement (Sub); his
Props. 4.4.7 and 4.4.9 (equal substitutions, equal instantiations) become one statement (F). The
case in which the head of an application is replaced is handled as in `def:action`: by the
statement for a smaller block. It is the typed counterpart of `lem:substitution`.

- **Form of the statement.** Prefix, block and depth, as in `def:action`: contexts Ξ.Θ.Φ and
  Ξ.Θ′.Φ[ρ], with ρ replacing Θ and fixing Ξ. The general rule Subst-Tm is the case Ξ = ().
- **Induction.** On the pair (number of entries of Θ, counted with the entries of their telescopes,
  and so on; derivation), lexicographically. The arity of Θ is not enough: an equational entry has
  no slot, yet the rule Hyp at an equational entry of the block needs the statement for the
  telescope of that entry. The count is invariant under substitution.
- **Order of proof at a given size n.** First (Sub) for all derivations, using (Sub) and (F) below
  n. Then (F), using (Sub) up to n and (F) below n.
- **Head cases.** A slot x of the block, declared with telescope Θ_x: x(t)[ρ] = ρ(x)[t[ρ]], and the
  statement is applied to the derivation of ρ(x) with the block Θ_x. An equational entry of the
  block: the same, applied to the derivation of the equation that ρ supplies. A sort slot of the
  block: the same for "B ok" and for Conv.
- **Where conversions come from.** As in his proofs, from the presupposition premises of the rules
  (his Rem. 4.3.16), which are sub-derivations. In (F) one more conversion is needed, between the
  two instances Θ_x[ρ] and Θ_x[ρ′] of the declared telescope of a slot of the block. It comes from
  (F) for the prefix of the block before that slot, which is smaller. This needs derivations of the
  well-formedness of the block, so the theorem is stated for well-formed contexts.
- **What already exists.** The facts (ii), (iii), (iv) in the proof of `prop:generation` are this
  proof for typing judgements, with equality borrowed from the cut-ful system. New: equality, the
  equational head case, and a self-standing statement.
- **What it replaces.** The proofs of `prop:inversion`, `prop:generation`,
  `prop:sort-injectivity` (about four pages), `lem:ctx-env`, `lem:uemura-translation`, the proof of
  `prop:hogat-sogat`, and the argument for conservativity.
- **Risk.** Not checked beyond this outline. Three places need care: the measure; the conversions
  in (F); the order in which symmetry, transitivity and context conversion for the derived forms
  are obtained. So the proof is written and refereed in the notes before any text depends on it
  (Phase 0), and until then the present proofs stay.
- **Precedents to cite.** Hereditary substitution in canonical LF (Watkins et al.; Harper–Licata),
  where the induction is on the erased simple type, which is our shape. Adams proves the
  corresponding results for TF only for specifications without equations or of order at most 2
  (his Thms 3.7–3.8, from an earlier note; to be checked before it is said).

---

## 3. New statements, precisely

### 3.1 Chapter 1 with kinds

Fix a set K of kinds. Arities and shapes are defined together: an arity is a list of shapes, and a
shape is a pair (α, κ) of an arity and a kind. S is the set of shapes; 𝔸 = 𝔽↓S is the category of
arities and renamings; J_S is the slot functor. For K = 1 these are the arities of the present
chapter. Expr(Γ)_κ is generated by: for x : Γ ∋ (α, κ) and t ∈ Args(Γ, α) =
∏_{i : α ∋ (δ, λ)} Expr(Γ ⋈ δ)_λ, the application x(t). 𝔼(Γ)_{(α, κ)} ≔ Expr(Γ ⋈ α)_κ, with
η(x) ∈ Expr(Γ ⋈ α)_κ for x : Γ ∋ (α, κ). Theorem: 𝔼 is a relative monad on J_S. The proofs are
those of the chapter with "arity of a slot" replaced by "shape".

### 3.2 The Kleisli category (new last section before the comparison with the λ-calculus)

For a renaming ρ : Γ → Δ, substitutions σ : Γ ⇒ Δ and σ₀ : Γ ⇒ Φ ⋈ Δ, and t ∈ Args(Γ, α):

- (a) e[η ∘ J_S(ρ)]^Ψ = (ρ ⋈ Ψ)_*(e): renaming is substitution.
- (b) e[σ₀]_Φ^Ψ = e[⟨inl, σ₀⟩]^Ψ: the action with prefix Φ is the Kleisli extension of σ₀ padded
  by the identity of Φ.
- (c) e[σ]^{Φ ⋈ Ψ} = e[σ ⋈ Φ]^Ψ (now `lem:currying`).
- (d) η(x)[⟨id_Γ, t⟩] = x(t) (now `lem:instantiation`).
- (e) inserting a block that no substitution touches commutes with the action (used for (c)).

Proofs: (a), (b), (e) by induction on e from `lem:identity-like`(2); (c) from (a), (e) and the
mirror image of (b); (d) from (b) and `lem:identity-like`(2). Checked: (b), and (c) in outline.
With `lem:kleisli-coproducts`, this is everything Chapters 2–4 use of Chapter 1: the prefixed
action never occurs after Chapter 1.

### 3.3 The canonical rules

Raw data as in §2.3 (F1), (F2). A raw context is a telescope over the empty arity. For a telescope
Θ = (A₁, …, A_n) over Γ and t, t′ ∈ Args(Γ↓, Θ↓), the derived forms are:

- Γ ⊢ t : Θ: for each i, with A_i = [Δ_i]B_i, the judgement Γ.Δ_i[t_{<i}] ⊢ t_i : B_i[t_{<i}]; with
  A_i = [Δ_i](l_i =_{B_i} r_i), the judgement Γ.Δ_i[t_{<i}] ⊢ l_i[t_{<i}] ≡ r_i[t_{<i}] :
  B_i[t_{<i}]; with A_i = [Δ_i]Type or [Δ_i]type, the form Γ.Δ_i[t_{<i}] ⊢ t_i ok.
- Γ ⊢ t ≡ t′ : Θ: for each slot entry, Γ.Δ_i[t_{<i}] ⊢ t_i ≡ t′_i : B_i[t_{<i}]; for a sort entry,
  the same head and equal arguments.
- Γ ⊢ B ok, for B = S(t) with S : [Θ]c ∈ Γ: Γ ⊢ t : Θ.
- ⊢ Γ: every entry [Θ]C of Γ, over its prefix Γ′, has ⊢ Γ′.Θ and C ok over Γ′.Θ, where a universe
  is ok, B is ok as above, and l =_B r is ok if Γ′.Θ ⊢ l : B and Γ′.Θ ⊢ r : B.

Rules, with x : [Θ]B ∈ Γ meaning that the entry declaring x, weakened to Γ, is [Θ]B:

    App      x : [Θ]B ∈ Γ     Γ ⊢ t : Θ     Γ ⊢ B[t] ok
             ⟹  Γ ⊢ x(t) : B[t]
    App-Eq   x : [Θ]B ∈ Γ     Γ ⊢ t ≡ t′ : Θ     Γ ⊢ x(t) : B[t]     Γ ⊢ x(t′) : B[t]
             ⟹  Γ ⊢ x(t) ≡ x(t′) : B[t]
    Hyp      [Θ](l =_B r) ∈ Γ     Γ ⊢ t : Θ     Γ ⊢ l[t] : B[t]     Γ ⊢ r[t] : B[t]
             ⟹  Γ ⊢ l[t] ≡ r[t] : B[t]
    Conv     Γ ⊢ a : S(t₁)     Γ ⊢ t₁ ≡ t₂ : Θ_S     Γ ⊢ S(t₂) ok
             ⟹  Γ ⊢ a : S(t₂)
    Conv-Eq  Γ ⊢ a ≡ a′ : S(t₁)     Γ ⊢ t₁ ≡ t₂ : Θ_S     Γ ⊢ a : S(t₂)     Γ ⊢ a′ : S(t₂)
             ⟹  Γ ⊢ a ≡ a′ : S(t₂)
    Refl, Sym, Trans

| Uemura §4.3.3 | Here |
|---|---|
| Var(x), MVar(X, f), Sym(S, I) | App at an entry with empty telescope, at a metavariable entry, at a signature entry |
| ≡-MVar, ≡-Sym | App-Eq |
| Asm(H, f), Axiom(H, I) | Hyp |
| TypeConv, TypeConvEq | Conv, Conv-Eq |
| Refl, Smtry, Trans | the same |
| Hyp(H), PropConv, proposition symbols | absent (Q3) |
| Γ → f : Δ, Γ → I : Ψ, Γ → e ok | Γ ⊢ t : Θ, Γ ⊢ B ok |
| well-ordered (Defs. 4.5.1–4.5.3) | ⊢ Γ |

The raw judgements of the natural model `\Raw` are then defined from these: Γ ⊢ [Θ]C iff ⊢ Γ.Θ and
C is ok over Γ.Θ; Γ ⊢ u : [Θ]C iff moreover Γ.Θ ⊢ u : B (C = B), or u is ok (C a universe), or
u = ⋆ and Γ.Θ ⊢ l ≡ r : B (C an equation); equality of entries is equality of telescopes entry by
entry and of conclusions, where two sorts are equal iff they have the same head and equal
arguments; equality of terms of [Θ]C is equality over Γ.Θ. Write 𝒥_c for this set.

### 3.4 The structural theorem (cut elimination)

Let ⊢ Ξ.Θ and ⊢ Ξ.Θ′, let t, t′ ∈ Args((Ξ.Θ′)↓, Θ↓) with Ξ.Θ′ ⊢ t : Θ, and let ρ = ⟨p_{Θ′}, t⟩ :
Ξ.Θ′ → Ξ.Θ.

- (P) If Γ ⊢ a : B then Γ ⊢ B ok; if Γ ⊢ a ≡ a′ : B then Γ ⊢ a : B and Γ ⊢ a′ : B.
- (W) Derivable judgements are stable under renamings of well-formed contexts.
- (η) If ⊢ Γ and x : [Θ]B ∈ Γ, then Γ.Θ ⊢ η(x) : B.
- (Sub) If Ξ.Θ.Φ ⊢ H, for H of either atomic form, then Ξ.Θ′.Φ[ρ] ⊢ H[ρ^{+Φ}].
- (F) If also Ξ.Θ′ ⊢ t′ : Θ and Ξ.Θ′ ⊢ t ≡ t′ : Θ, with ρ′ = ⟨p_{Θ′}, t′⟩, and Ξ.Θ.Φ ⊢ a : B, then
  Ξ.Θ′.Φ[ρ] ⊢ a[ρ^{+Φ}] ≡ a[ρ′^{+Φ}] : B[ρ^{+Φ}].

Corollary. 𝒥_c is a typing on `\Raw` (`def:typing`), closed under the rules Π-Ty, Π-Tm, Π-TyEq,
Π-TmEq, Type-Ty, Elem-Ty, Elem-TyEq, Eqn-Ty, Eqn-Tm, Eqn-TyEq of `fig:tos` (without the environment
premises), and contained in every such typing. In particular the syntax `\Syn` exists by
`prop:quotient`, and the rules above are exactly the judgements of the present ToS^ω after Q1.

Consequences that become definitions or one-line remarks: `prop:inversion`, `cor:entries`,
`prop:generation`, `prop:sorts-of-type`, `prop:sort-injectivity`.

### 3.5 Models of ToS^ω after Q1 (`def:model`)

A natural model with subpresheaves Ty_v ⊆ Ty_m ⊆ Ty; closed types U_v, U_m; decodings
El_v : [U_v] → Ty_v and El_m : [U_m] → Ty_m; Π and lam as now; Id and refl for the terms of El_v(S)
and of El_m(S). No map i. In `\Syn`: U_v = [type], U_m = [Type], and El of the class of a sort
expression B is the class of the conclusion B; the levels are the classes of the variable and of
the metavariable entries.

### 3.6 Two further examples of second-order models against models

"Second-order model" and "has function contexts" are the terms of M part C. Checked in this
session, not refereed.

**Dependent types without Π.** Σ₀ = (ty : Type, tm : [A : ty] type).

1. A second-order model over S is a natural model (S, ϖ : Tm → Ty) (Uemura, Ex. 4.8.5).
2. The first function context is Δ₁ = (f : [x : tm(A)] tm(B(x))) over Φ₁ = (A : ty,
   B : [x : tm(A)] ty). The extension M̃ sends Φ₁ to P_ϖ(Ty), Φ₁.Δ₁ to P_ϖ(Tm), and the projection to
   P_ϖ(ϖ). So the first condition is: for every Γ, A ∈ Ty(Γ), B ∈ Ty(Γ.A) there are an object
   Γ.[A]B, a morphism p : Γ.[A]B → Γ and ev ∈ Tm(Γ.[A]B.A[p], B[p^{+A}]) such that every pair
   (σ : Δ → Γ, b ∈ Tm(Δ.A[σ], B[σ^{+A}])) is (p ∘ τ, ev[τ^{+A[p]}]) for exactly one τ. The further
   conditions are the same for families over such contexts.
3. Π-types give function contexts: Γ.[A]B = Γ.Π(A, B). Not conversely.
4. A model without Π-types: S = Set, Ty(Γ) the Γ-indexed families of subsets of ℕ. It has function
   contexts because Set is locally cartesian closed (M, Cor. C4(1)). It has no Π-types:
   Tm(1.ℕ, ℕ) is uncountable and every Tm(1, P) is countable.
5. A second-order model without function contexts: the same types over the category of countable
   sets. An object representing Δ ↦ Tm(Δ.ℕ, ℕ) would have ℕ^ℕ points.
6. A model of `ex:w-types` is a natural model with function contexts and operations W, sup, wrec;
   the premise d of wrec is a term over Γ.A.[B]W.[B]C(…). This is what "W-types without Π-types"
   means semantically.

**The untyped λ-calculus.** Σ_β = the entries tm, ap, λ and the β-axiom of `ex:lambda-mu`.

1. A second-order model over S is an object d with the products Γ × d, a morphism
   ap : d × d → d, and maps lam_Γ : S(Γ × d, d) → S(Γ, d), natural in Γ, with
   ap ∘ (lam_Γ(b) × d) = b.
2. It has function contexts iff the exponential d^d exists, with its products, and likewise the
   interpretation of every simple type over d. Then lam is a morphism d^d → d, ap corresponds to
   d → d^d, and β says that d^d is a retract of d: a reflexive object, the classical notion of
   model.
3. With the η-axiom, lam and ap are inverse, d^d ≅ d, and every second-order model has function
   contexts.
4. A second-order model without function contexts: S the full subcategory, on the finite powers of
   Pω, of the category of continuous lattices and continuous maps; d = Pω with the graph model.
   The function space [Pω → Pω] is a retract of Pω and is isomorphic to no Pω^n: these are Boolean
   algebras, and in [Pω → Pω] the identity has no complement (a complement g would have
   g(∅) = ω, hence g = ⊤). The restricted Yoneda functor is fully faithful on retracts of objects
   of S, so the presheaf S(− × d, d) is not representable. In the category of all continuous
   lattices the same d is a model.
5. In the base of the initial model, the context (f : [x : tm] tm) splits the idempotent
   x ↦ λ({y} ap(x, y)) of (x : tm): the two composites were computed.

Citations needed, from memory, to be verified, bib entries from the author: Scott (Pω, continuous
lattices), Koymans or Barendregt (reflexive objects), Hyland 2017 (λ-theories as algebraic
theories).

---

## 4. Target outline

| New | Content | From |
|---|---|---|
| Introduction | results, the chain of §6, dictionary, related work, reading guide | new |
| 1 Raw syntax | over a set of kinds; ends with the Kleisli category; comparison with the λ-calculus | Ch. 1, parts of §2.2 and §2.4.1 |
| 2 Judgements | natural models with telescopes; raw natural model; typings and saturated subquotients | §2.1–2.3, parts of §3.1 and §4.3 |
| 3 The framework ToS^ω | entries; canonical rules; Uemura's framework as the second-order fragment; signatures and examples; structural theorem; the typing presentation | §2.4, §4.1 |
| 4 Initiality | models; the syntax as a model; uniqueness; interpretation | Ch. 3 |
| 5 Theories | CwRs and adjoining; Cl(Σ) and Cl_so(Σ); generators; free generation | §4.2–4.4 |
| 6 Second-order theories and models | Π-closure; Uemura's syntactic CwR; reduction to order 2; models | §4.5–4.6, new |
| Conclusion | limits (finite signatures, no propositions, no sort equations), open questions | new |
| Appendices | A structural theorem; B interpretation; C proofs for Chapters 5–6 | notes |

If Q5 is declined, Chapters 2–3 stay one chapter and 5–6 stay one chapter; the order of the items
below does not change.

---

## 5. The steps

Phases 1 and 2 depend on no decision except Q5 and Q13 and can start at once. Phase 3 needs Q1, Q2,
Q6 and, for items 3.18–3.24, Phase 0. Later phases need the earlier ones. After every item the
rest of the text is made consistent and each such edit is listed (standing instruction of
2026-11-27).

### Phase 0. The proof of cut elimination, in the notes

Nothing in the text changes in this phase.

- **0.1 [math] Write the canonical system.** New file `notes/tos-canonical.tex`: §3.3 above in
  full, with the letter conventions. *Why:* every later item cites it, and its exact form (which
  premises, which derived forms) must be fixed before proofs start. F.
- **0.2 [text] Rule-by-rule table against Uemura §4.3.1–4.3.3 and Defs. 4.5.1–4.5.3.** *Why:* this
  table is the whole proof of item 3.11; writing it first is what forces our rules into his form
  (presuppositions as premises, conversion through equal instantiations). F.
- **0.3 [math] (P), (W), (η) of §3.4.** *Why:* needed by (Sub); (η) is what makes the rules Wk and
  Var of a typing hold. The proof of (η) is fact (ii) in the proof of `prop:generation`. F.
- **0.4 [math] (Sub) and (F) of §3.4,** by the induction of §2.4. *Why:* this is the theorem. F.
- **0.5 [math] The corollary of §3.4:** 𝒥_c is a typing, closed under the rules, and least.
  Includes symmetry and transitivity of the derived equalities and conversion of contexts, in an
  order that does not use `lem:admissible` before 𝒥_c is known to be a typing. *Why:* it connects
  the canonical rules to Chapter 2 and to Chapter 3 as written. F.
- **0.6 Referee.** One independent reader for 0.3–0.5 (an agent with the notes file and Chapter 1
  only). Optional: a small script with raw expressions, hereditary substitution and a checker for
  the canonical rules on the equation-free examples, to test (Sub) on instances. *Why:* the proof
  is the base of Phases 3–7; two earlier definitions failed only at this kind of check. F.
- **0.7 [mech] Audit of citations.** For every citation of `prop:inversion` (15), `prop:generation`
  (10), `cor:entries` (7), `prop:sorts-of-type` (5), `prop:sort-injectivity` (1), `lem:ctx-env`
  (14), `def:ctx-env` (17), write what replaces it. *Why:* shows before any edit that nothing in
  Chapters 3–4 needs more than the corollary. F.

### Phase 1. Chapter 1 (`chapters/raw-syntax.tex`)

- **1.1 [mech] Kinds in `def:arities` (line 41).** Arities and shapes over a set K as in §3.1;
  𝔽↓S and J_S are defined here. *Why:* `def:arities`, `def:sorted-sets` and `def:kinds` are three
  copies of one definition, and the theorem of the chapter is used later only for the kinded
  syntax, for which it is not proved. R, the author's proposal.
- **1.2 [mech] `def:expressions` (83) and the polynomial remark (91) with kinds.** *Why:* as 1.1. R.
- **1.3 [text] `ex:layers` (105) with kinds:** ℕ : []ty, + : [[]tm, []tm]tm, Π : [[]ty, [[]tm]ty]ty,
  B : [[]tm]ty, n : []tm. *Why:* the example becomes the raw skeleton of `ex:dtt`, and the notation
  of the chapter introduction (B : [x : tm(A)] ty) erases to it literally. R.
- **1.4 [mech] Renamings, 𝔼, η-expansion (120–173) re-indexed by shapes.** R.
- **1.5 [mech] Substitution, `def:action`, the relative-monad theorem and its lemmas (175–429)
  re-indexed.** No proof changes. R.
- **1.6 [mech] Remove the doubled phrase at line 271** ("η : _∋_ ⇒ 𝔼 from … η : _∋_ ⇒ 𝔼"). S.
- **1.7 [math] New section "The Kleisli category of expressions"** after the proof of
  `relative-monad`: `lem:kleisli-coproducts` (moved from `well-formed-syntax.tex:327`, stated for a
  relative monad on J_S), and (a)–(e) of §3.2 with proofs. One closing sentence: later chapters use
  only this section. *Why:* `lem:currying` has the proof "By associativity" and `lem:instantiation`
  "Easy"; both need (b), which is stated nowhere; (a) is used tacitly whenever p_A = inl. The
  author wanted σ ⋈ Φ in Chapter 1 (2026-10-26). R.
- **1.8 [mech] Move `def:module` and its remark** from `well-formed-syntax.tex:413–421` to §1.3.1.
  *Why:* a notion about relative monads, defined in the middle of the construction of the raw
  natural model. R.
- **1.9 [text] `rem:three-levels` (431) restated with the coproducts of 1.7** (two sentences).
  *Why:* the three displayed laws are then functoriality of the Kleisli extension. R, optional.
- **1.10 [mech] §1.4 for base types K** (447–571): simple types over K, ⟦([s₁, …, s_n], κ)⟧ =
  ⟦s₁⟧ → ⋯ → ⟦s_n⟧ → κ; `prop:lambda`, `cor:kleisli` for every K; one notation for 𝔽↓Ty (now also
  "Fin↓Ty", "J_t"). *Why:* the comparison is then with the λ-calculus whose base types are the
  judgement forms, which is the form in which Chapter 3 of the new outline uses it. R.
- **1.11 [mech] Citation at line 463:** Keller–Altenkirch §3.1 has three mutual datatypes, not
  "a single rule". S.
- **1.12 [text] Restore `rem:ccc` (commented out at 564) for general K:** Kl(𝔼)^op is the free
  cartesian closed category on K. *Why:* it is the conceptual content of the chapter in one line,
  and the models example 7.5 cites it. R, M B3.
- **1.13 [text] The two remarks on "the formalization" (75–81) and lines 115, 570:** state once what
  is formalised and where, or remove (Q11). The second remark (a monoid of arities with a slot
  function) does not cover kinds as stated. *Why:* nothing later in the dissertation returns to a
  formalisation. R.
- **1.14 [mech] Chapter introduction (5–37):** "metavariable" spelled as in the other chapters; one
  sentence saying that an arity keeps of a judgement form only its kind. R.
- **1.15 [mech] Bridge in `well-formed-syntax.tex`:** `def:kinds` (807) becomes "K ≔ {ty, tm}";
  `prop:kinded-monad` (824), `lem:currying` (830), `lem:instantiation` (846) become citations of
  Chapter 1; `def:sorted-sets` (278) is deleted; the notations 𝔸̃, S, |𝔸| in `def:hypothetical`
  and after are unified. *Why:* consistency after 1.1–1.8; the kinds change to three only in
  Phase 3. R.

### Phase 2. Natural models and typings (`chapters/well-formed-syntax.tex`, §2.1–2.3)

- **2.1 [mech] Telescopes in a natural model.** Move `lem:telescope-pullback`
  (`theories.tex:348`) to §2.1, with the lift σ^{+A} of `initiality.tex:33`. *Why:* the calculus of
  telescopes is developed four times (raw telescopes §2.4.1, single types §3.1, semantic telescopes
  §3.3, general §4.3); the general one is stated last. R, RS 1 (M1).
- **2.2 [mech] Move P_ϖ and the notation [A]** (`initiality.tex:33–53`) to §2.1. *Why:* general
  notions of a natural model; M B1 uses P_ϖ again. R.
- **2.3 [text] `prop:trivial-fibrations` (230):** keep the definition of a trivial fibration and
  items (2) and (4); drop the factorisation system of item (1), the free objects (line 220) and
  item (3), or keep (1) as one cited sentence. *Why:* only (2) and (4) are cited (six times and
  once); the rest serves to justify a name. R.
- **2.4 [text] Lines 259–262** (marked "this still needs some reworking"): delete, or two sentences
  after 2.3. R.
- **2.5 [mech] `lem:shaped-fiberwise-surjection` (302):** keep only its last claim (equal images
  have the same shapes), which is the part cited. R.
- **2.6 [mech] Merge `def:subquotient` (264) and `def:shaped-subquotient` (310).** *Why:* the same
  definition twice. R.
- **2.7 [text] `prop:rmnd-shaped` (379) becomes a remark** with the statement only (Q13). *Why:*
  never cited; one page of proof. R.
- **2.8 [mech] Delete `lem:saturated-factorisation` (750).** Never cited. R.
- **2.9 [text] `lem:limits` (160) for every generalised algebraic theory extending 𝕋_NM.** *Why:*
  `lem:mod-limits` (`initiality.tex:149`) says its proof "applies verbatim". R.
- **2.10 [text] Split `lem:saturated` (727):** its first half as a lemma about a contextual
  sub-natural-model with a shape-preserving morphism that sends canonical isomorphisms to
  identities. *Why:* `cor:sub-typing`(1) (782) says that half "applies verbatim". R.
- **2.11 [math] `lem:lifting` (1000) for every typing,** as a corollary of `prop:quotient` in §2.3:
  a sub-natural-model is closed under reindexing and lifts of telescopes, and a morphism of natural
  models preserves them; with `lem:typing`(2) this is both parts. The notations Γ ⊢ t : Θ of
  lines 989–996 move with it. *Why:* the present proof is a page of rule-pushing for one type
  theory. Checked. R.
- **2.12 [mech] §2.2 after 1.7, 1.8, 1.15:** `def:sorted-sets`, `lem:kleisli-coproducts`,
  `def:module` are gone; references updated. R.
- **2.13 [mech] Slips:** stray text after `\begin{proof}` (127); the comment `%here` (641); S⁺ is
  used and never defined (443); `\mathsf{B}(S)` against `\cat{B}(S)` (311); "base change along
  |_|" where the diagram says fst (438). S, R.
- **2.14 [mech] `def:tnm` (132):** cite Kaposi–Xie Def. 4 or Defs. 14–15 for the sugared notation,
  not Defs. 12–13. S.
- **2.15 [mech] One name for the syntax:** 𝒬_𝒥 (`prop:quotient`), 𝒲/≡ (`def:type-theory`) and
  `\Syn` are the same object. R.
- **2.16 [text] Optional: define a morphism of natural models by the four equations of
  `lem:nm-morphism`,** and state the squares of `def:nm-morphism` as the remark. *Why:* everything
  later uses the equations. R.
- **2.17 [mech] Split the chapter (Q5):** §2.4 becomes a file of its own; the author adds the
  `\include`. R.
- **2.18 [text] Chapter introduction (6)** for the general chapter: what a typing is, and that the
  one type theory of the dissertation follows. R.

### Phase 3. The framework ToS^ω (now §2.4 and §4.1)

- **3.1 [mech] Kinds.** K ≔ {Type, type, term}; `def:kinds` is this sentence. *Why:* F1. With two
  kinds, whether a sort lies in `type` is a judgement, which is the only reason the levels are
  judgements (`rem:uemura-rules`). F, Q1.
- **3.2 [text] `def:hypothetical` (854):** conclusions (a sort expression of either kind); the kind
  of a conclusion (Type ↦ Type, type ↦ type, B ↦ term); telescopes and entries in three classes as
  in F2. *Why:* F2; the hypotheses of an entry are restricted by the grammar, as in Uemura. F, Q1.
- **3.3 [mech] `def:order` moves here** from `theories.tex:58`. *Why:* a notion about raw entries;
  now defined in Chapter 4, again for telescopes in `def:cl-so` and for bound variables in §4.6. R.
- **3.4 [mech] `def:entry-action` (878), `lem:entry-modules` (893):** the three classes are
  submodules, since substitution preserves kinds; the proof is one line from 1.7. *Why:* the proof
  now reads "Easy". F, R.
- **3.5 [text] `def:telescope-operations` (907), `lem:telescopes` (925) become a remark:** in
  `\Raw` the telescopes of 2.1 are the raw telescopes, and Γ.Θ, p_Θ, σ^{+Θ}, ⟨id, t⟩ are computed
  on arities by ⋈. *Why:* 2.1. R.
- **3.6 [mech] `prop:tos-raw` (948)** with three kinds. F.
- **3.7 [text] Judgement forms (new definition, replacing `def:ctx-env`, 1024):** the two atomic
  forms and the derived forms of §3.3; "variable context" and "environment" are telescopes of the
  class with ⊢ Γ.Θ. *Why:* F3. F, Q2.
- **3.8 [text] The canonical rules (new figure):** §3.3. F, Q2.
- **3.9 [text] The explanation of the rules (1086–1090), rewritten and shorter.** The paragraph on
  why the environment premise recurs disappears with the premise. F.
- **3.10 [text] `ex:ctx-env` (1046) adapted:** the telescope (X : [x : i] o) with o declared in
  Type is not a variable context by the grammar; no appeal to `prop:sorts-of-type`. F.
- **3.11 [text] Uemura's framework as the second-order fragment:** `rem:uemura-rules` (1092)
  becomes a proposition with the table of §3.3 and the statement of §2.3; the conventions (no
  proposition symbols, finitely many symbols, coercions unwritten, zones) are said here once.
  *Why:* this is where "every SOGAT is a HOGAT of order 2" becomes visible. F, Q3.
- **3.12 [text] Remark on propositions:** a proposition symbol is presented as a sort with the
  axiom [p, q : P] p = q; cubical cofibrations as the example. *Why:* says what the omission of Q3
  costs. F.
- **3.13 [text] Signatures and examples move here (Q6):** a signature is a well-formed context;
  the notation of `theories.tex:64`; the examples `ex:categories` to `ex:handlers` (68–187).
  *Why:* the reader sees dependent type theory and W-types as contexts right after the rules, and
  the examples use nothing of Chapter 3. R.
- **3.14 [text] `rem:non-examples` (`theories.tex:189`) adapted:** all four are now not entries, by
  the grammar; none needs a non-derivability result. F.
- **3.15 [mech] `ex:funsplit` (`theories.tex:140`):** ap has order 2, not 1 (its implicit B has
  order 1). S.
- **3.16 [mech] After `def:order` (`theories.tex:62`):** "the HOGATs of order 1 are the generalised
  algebraic theories" needs "with all sorts declared in Type"; `ex:one-sort` is a counterexample
  as it stands. S.
- **3.17 [text] A running example:** the signature of `ex:dtt` with the derivation of
  Π(A, {x}B(x)) by App, placed after 3.8. *Why:* the rules are now followed by no example of a
  derivation. R.
- **3.18 [text] The structural theorem (§3.4) stated, with a sketch of at most 1½ pages;** the
  full proof is an appendix (Phase 0, item 8.6). F, Q2.
- **3.19 [text] The typing presentation:** the corollary of §3.4, with `fig:tos` (1055) reduced to
  the rules for entries (no Incl-Tm, Incl-TmEq; no environment premises; Elem-Ty for either
  universe) and `def:tos` (1096) restated. *Why:* this is the form in which Chapter 3 reads the
  syntax as a model. F, Q2.
- **3.20 [mech] Delete `lem:ctx-env` (1105).** Its three parts hold by the grammar and by 2.11. F.
- **3.21 [text] `prop:inversion` (1122) and `cor:entries` (1169) become one corollary without
  proof;** the 1½-page proof is deleted. F.
- **3.22 [text] `prop:generation` (1226) becomes a corollary;** its second alternative
  (c = type, c′ = Type) is gone; the two-page proof is deleted. F.
- **3.23 [text] `prop:sorts-of-type` (1252) and `prop:sort-injectivity` (1262) become remarks:**
  the first holds by kinds, the second by the definition of equality of sorts. F.
- **3.24 [text] `fig:tos-admissible` (1186), `prop:tos-admissible` (1205), `rem:app` (1215):** App,
  App-Eq, Hyp are now rules; Inst, Inst-Eq and "η(x) : A" are (Sub) and (η). F.
- **3.25 [text] Remark on precedents:** the shape of an entry is its simple-type erasure, and the
  induction of 3.18 is that of hereditary substitution in canonical LF; Adams' results for TF. R.
- **3.26 [text] Remark on infinitely many symbols (Q3):** what is lost, and that Uemura's item 1
  after Prop. 4.8.4 (colimits of chains) is the route to an extension. F.

### Phase 4. Initiality (`chapters/initiality.tex`)

- **4.1 [text] `def:model` (55) as in §3.5.** *Why:* follows Q1; the square with i goes. F, Q4.
- **4.2 [mech] The unpacking paragraph (99–105) and `rem:model-precedents` (107)** adjusted. F.
- **4.3 [text] One remark after `def:model`: what the three levels are.** Types are what a
  signature declares; telescopes of metavariable types are the objects of a CwR; telescopes of
  variable types are its representable maps; Π over them is pushforward; Id is an equaliser. *Why:*
  the definition is now motivated only by the syntax, and Chapter 5 (new outline) uses exactly this
  reading. R.
- **4.4 [math] Environments, contexts, iterated products in a model:** Π_Δ, lam_Δ, app_Δ, and the
  facts (M2) "Π(A, C) with ev is a pushforward of p_C along p_A" and (M3) "p_{Id(l, r)} is an
  equaliser" of RS 1, for every model. `lem:pushforward` (`theories.tex:374`) is their source.
  *Why:* `prop:points`(1) uses `lem:pushforward` for the presheaf model "by its proof". Chapter 4
  still speaks only of `\Syn` and the presheaf model. R, RS 1.
- **4.5 [mech] `def:ttos` (111), `lem:tos-models` (136)** for 4.1. F.
- **4.6 [mech] `lem:mod-limits` (144)** cites 2.9. R.
- **4.7 [text] `prop:syn-model` (175):** the row for i goes; the proof no longer needs inversion,
  and the levels are raw classes. F.
- **4.8 [text] Uniqueness (205–229):** with the canonical rules, every type and term of `\Syn` is
  obtained from generic terms by the operations of a model, by induction on a canonical
  derivation; `prop:minimality` keeps its statement with this proof (Q13). *Why:* the present
  proof builds an auxiliary typing and checks all rules, because `prop:generation` did not exist
  when it was written. R.
- **4.9 [mech] Terminology in §3.3:** the assignment ρ and the model Env(𝒟) get names other than
  "environment". *Why:* the word has three meanings (Uemura's, ρ, Env(𝒟)). R.
- **4.10 [text] §3.3 (231–281) and `notes/initiality-full.tex` for 4.1:** boundaries are a
  universe, a sort of either universe, or an equation; the paragraph on reading the universe off
  the head (260) goes. F.
- **4.11 [text] Sketch of proof of `prop:interpretation-morphism` (273):** unchanged in method if
  3.19 is kept; one sentence on the canonical rules. F.
- **4.12 [text] Closing paragraph after `thm:initiality`:** what later chapters use (initiality;
  the description of the operations in `prop:syn-model`; the canonical rules). *Why:* makes the
  interface between the syntactic and the semantic half explicit. R.
- **4.13 [mech] Chapter introduction (28)** adjusted. R.

### Phase 5. Theories: Cl(Σ) and free generation (`chapters/theories.tex`, §4.1–4.4)

Statements and proofs of the RS items are in `chapter4-restructuring-handoff.md`, §4.

- **5.1 [text] §4.1 after 3.13:** `def:hogat` (48), `not:hogat-judgements` (52), the paragraph on
  orders and on Uemura's SOGATs. R.
- **5.2 [text] §4.2 in two sections:** what is recalled from Uemura (`def:cwr` to
  `thm:uemura-initial`, slices), and what is new (Π-closed, Π-closure, judgements of a CwR,
  adjoining). *Why:* the section is announced as a recollection and half of it is new. R.
- **5.3 [text] The adjoining vocabulary compressed:** `def:jdg-action` (282), `def:transport`
  (301), `def:pairs` (315), `def:restriction` (319) as one definition; formulas to the notes.
  *Why:* six definitions precede the first theorem. RS 6. Revisits the split requested 2026-12-02.
- **5.4 [mech] `lem:transfer` (659) moves after `def:indeterminate` (327).** *Why:* a general fact
  about CwRs, used in §4.5 twice and in §4.6. RS 6, R.
- **5.5 [mech] `lem:yoneda-pushforward` (513) and the paragraph on 𝒟̂ (633) move to the recalled
  section.** *Why:* general facts, used in three later sections. R.
- **5.6 [math] The display-map lemma** (RS 1): classes 𝔙 ⊆ 𝔐 with (D1)–(D5); 𝔐/X is a CwR;
  pullback and structure-preserving functors are morphisms. *Why:* the CwR structure is verified
  three times by recursion on telescopes (in `\Syn`, in presheaves, for Cl_so). RS 1.
- **5.7 [text] Cl(Σ) and Cl_so(Σ) defined together as slices** (`def:cl` 342, `def:cl-so` 607).
  With Q1, condition (D2) holds by the grammar and (D3) by the form of metavariable entries.
  RS 1, RS 3.
- **5.8 [text] One paragraph after the definition: Cl(Σ) read as a type theory** (objects are
  judgement forms, morphisms derivable rules, representable maps contexts), with the example that
  for ty, tm the only difference from Uemura's CwR is that P_∂(∂) is representable. *Why:* the
  chapter never says why these objects and these maps. C.
- **5.9 [text] One corollary carrying the labels `prop:cl-cwr`, `prop:cl-pi-closed`,
  `lem:weakening`, `lem:cl-so`.** Their proofs go. RS 1.
- **5.10 [mech] `def:entry-judgement` (459):** citations updated (3.21, 3.24). F.
- **5.11 [math] Generators of Cl(Σ)** (RS 4): sorts are free, Sort ≅ ∐_S よ(Θ_S); elements are
  pullbacks of generic sections or of counits. Proof by the canonical rules. *Why:* states
  generation once, categorically; `prop:uniqueness`, adequacy and `ex:one-sort` use it. RS 4, F.
- **5.12 [text] `def:hogat-model` (484), `thm:hogat-initial` (488):** for order 2 this is not
  Uemura's notion of model (forward reference to Phase 7); `thm:free` covers Π-closed targets, so
  for DFib_S only uniqueness holds in general; "initial" means initial in the (2,1)-category. C, S.
- **5.13 [mech] `rem:hogat-models` (498)** becomes a pointer to the models section. M §6.
- **5.14 [math] One presheaf model for every small CwR** (RS 2): `def:presheaf-model` (521) with
  all types at both levels. *Why:* Theorem 2 then has the proof of Theorem 1; `lem:yoneda-so` and
  the detour through 𝒟̂ go. RS 2, Q7.
- **5.15 [text] Lemma E (`lem:presheaf-model`, 529) in its new form:** the classes of maps fibred
  in objects, resp. in representable maps, of 𝒟 can serve as the two levels iff 𝒟 is Π-closed.
  RS 2, Q7.
- **5.16 [math] The interpretation lemma** (RS 2): display maps of the interpretations of variable
  types of order 0 and of metavariable types of order ≤ 1 are representable for every 𝒟; of all
  orders iff 𝒟 is Π-closed. RS 2.
- **5.17 [text] `def:point-morphism` (541), `prop:points` (547)** restated with 5.6 and 5.16. RS 2.
- **5.18 [text] One uniqueness proposition for Cl and Cl_so** (`prop:uniqueness` 574,
  `lem:uniqueness-so` 625). The proof stays a sketch; the induction is in the appendix. RS 4.
- **5.19 [text] One theorem of free generation, one proof** (`thm:free` 505, `thm:free-so` 649).
  RS 3, Q8.
- **5.20 [mech] `def:freely-generated` (471):** dropped, or kept as the name of the conclusion.
  RS 3.
- **5.21 [mech] `notes/theories-full.tex`** follows 5.3–5.19.

### Phase 6. Second-order theories and the reduction (§4.5–4.6)

- **6.1 [text] Opening of the section with the chain**

      Cl^U(T) = Cl_so(Σ_T) ⊆ Cl(Σ_T) ≃ Cl_so(Σ_T)^Π.

  *Why:* the summary of the section exists only in `chapter4-plan.md`. R.
- **6.2 [mech] `cor:pi-closure` (676):** proof by `lem:transfer`, unchanged. RS 3.
- **6.3 [mech] `ex:one-sort` (686)** cites 5.11. RS 4.
- **6.4 [text] Uemura's syntactic CwR is Cl_so:** one proposition replacing
  `lem:uemura-translation` (692), `cor:adequacy` (700) and `prop:hogat-sogat` (710). For a finite
  SOGAT T without proposition symbols, Σ_T is a signature of order 2 and Cl^U(T) = Cl_so(Σ_T),
  environments and instantiations being the same; every signature of order 2 is Σ_T. Proof: 3.11
  and 3.18. *Why:* the comparison is now a syntactic translation, its converse, and a comparison of
  universal properties. F, Q9.
- **6.5 [text] The sentence on conservativity (708):** ToS^ω is conservative over Uemura's
  framework because a canonical derivation over a second-order context stays within second-order
  contexts. The word stays here only (decision 13 of `chapter4-plan.md`). F.
- **6.6 [text] One remark:** by 6.4, the second half of 5.19 is Uemura's Thm 4.8.18 for these
  theories, proved here from initiality. Q8.
- **6.7 Fallback for 6.4** if Phase 0 is not completed: adequacy from the two universal properties,
  in both directions (RS 5), with the existence form of `lem:transfer`. RS 5.
- **6.8 [mech] §4.6 (718–796):** citations updated; `lem:naming`(2) cites 5.16 where it used
  "metavariable type of the presheaf model". RS 6, RS 2 (pitfall).
- **6.9 [text] The closing paragraph of §4.6 (769)** keeps what concerns the reduction; the part on
  models moves to Phase 7. M §6.
- **6.10 [text] One sentence at `lem:weakening`:** a morphism of `\Syn` between signatures is an
  interpretation of one theory in another, the typed form of the transformations of the
  introduction of Chapter 1; Cl is functorial in it. *Why:* closes the story begun on page 4. R.

### Phase 7. Models (new section; statements in `chapter4-models-handoff.md`)

- **7.1 [text] Compact generation of Mod(Σ)** (Prop. A1, Uemura's Prop. 5.2.1), with the sentence
  on why Π-closedness does no harm. *Why:* it is the reply to his objection to closing
  representable maps under pushforward (Rem. 3.2.12). M A.
- **7.2 [math] Change of theory** (Prop. A2): restriction along a morphism of type theories has a
  left adjoint; instances σ^* and ι_Σ. M A.
- **7.3 [text] Elements of a pushforward** (Lemma B1): binding is context extension. M B.
- **7.4 [text] Models slot by slot** (Prop. B2) with the table of inhabitants. *Why:* the chapter
  defines models and never says what one is. M B, R.
- **7.5 [text] Example: one sort** (B3): second-order models are objects with products; models
  have the iterated exponentials; the initial model is the raw syntax of Chapter 1, the free
  cartesian closed category on one object (1.12); a morphism of second-order models that is not a
  morphism of models. M B3.
- **7.6 [text] Example: dependent type theory with Π** (B4): every context is isomorphic to one of
  order 0, so the two notions of model agree and are natural models with Π-types. *Why:* the
  anchor: for the standard theory nothing changes. M B4, R.
- **7.7 [text] Example: dependent types without Π** (§3.6, first example). *Why:* shows what a
  function context is in a natural model, a model that has them without Π-types, one that lacks
  them, and what a model of `ex:w-types` is. F; the author asked for two more examples.
- **7.8 [text] Example: the untyped λ-calculus** (§3.6, second example; Q14). *Why:* the two
  notions are a known pair, a λ-theory against a reflexive object, with a classical separating
  example, and they agree under η. F.
- **7.9 [text] Example: an operator of order 3** (B5): effect handlers, with
  handle : C × C^V × C^{V × C^V} → C; or W-types, already covered by 7.7(6). M B5.
- **7.10 [text] Extension of a second-order model to presheaves** (Prop. C1). M C.
- **7.11 [text] Definition: has function contexts.** M C.
- **7.12 [text] Models are second-order models with function contexts** (Prop. C2). M C.
- **7.13 [math] Morphisms** (Prop. C3): through Uemura's Prop. 5.2.10 if the route is checked;
  otherwise faithfulness only. M C.
- **7.14 [text] When the two notions agree** (Cor. C4): locally cartesian closed base; every
  context isomorphic to one of order 0; the counterexample. M C.
- **7.15 [text] The free model** (Prop. C5) and what is not true or not known. Replaces the
  sentence at line 684. M C.
- **7.16 [text] One sentence for every order:** Mod(Σ) ≃ Mod(Σ_so). M.
- **7.17 Optional: the embedding** (C6, `prop:completion` of the notes), only on the author's word,
  never under the name "conservativity". M C6.
- **7.18 [mech] `notes/theories-full.tex`:** proofs of 7.2, 7.10–7.15 and the computations of
  7.5–7.9.

### Phase 8. Front matter, back matter, consistency

- **8.1 [text] Chapter introductions:** `theories.tex:43` stops at §4.4. S.
- **8.2 [text] Introduction (new file; the author adds the `\include`):** the problem; the results
  as numbered theorems (relative monad; cut elimination; initiality; free generation; Π-closure and
  Uemura's CwR; reduction; models); what higher order buys and what it does not, now said only in
  the last paragraph of §4.6; the two notions of model. *Why:* the reader is never told the
  results. R.
- **8.3 [text] The dictionary,** one table across the levels: entry, type of a model, judgement of
  a CwR; environment, telescope of metavariable types, object; variable context, telescope of
  variable types, representable map; [Δ]_, Π, pushforward; l =_B r, Id, equaliser; Type and type,
  the universes, adjoining a sort. R.
- **8.4 [text] Related work in one place:** Uemura; Kaposi–Xie (their future-work item on Uemura's
  semantics, their slice remark); Bocquet's thesis and Bocquet–Kaposi–Sattler ("higher-order
  theory" there means locally cartesian closed: say that a HOGAT is not that); Gratzer–Sterling;
  Arkor–McDermott (the simply typed precedent of the Π-closure); Adams; Voevodsky;
  Haselwarter–Bauer. R, S.
- **8.5 [text] Conclusion (new file):** limits (finite signatures, no proposition symbols, no
  equations between sorts), open questions (infinite signatures; whether every Π-closed CwR is a
  Cl(Σ); a direct translation of HOGATs to GATs; ι_! beyond the initial model). R.
- **8.6 [mech] Appendices (Q12):** A, the proof of 3.18; B, `notes/initiality-full.tex`; C,
  `notes/theories-full.tex`. *Why:* both central theorems have a half that is only sketched, with
  the proof in files the dissertation does not include. R.
- **8.7 [text] Index of notation and terms.** *Why:* near-synonyms across levels (entry, type,
  judgement; slot, variable, symbol; expression, term, element, inhabitant). R.
- **8.8 [mech] Sweep:** "well-typed" against "well-formed" (chapter title, `def:well-formed`);
  "metavariable"; "order", never "rank". R.
- **8.9 The title** ("Higher-rank syntax"), Q11. S.
- **8.10 [mech] Bib entries needed from the author:** Bocquet's thesis (`Bocquet2023` is another
  text), Arkor–McDermott, Scott, Koymans or Barendregt, Hyland. `HarperLicata2007` and
  `WatkinsEtAl2002` are already there.
- **8.11 Macros, for the author:** `\snd` is defined as `\mathsf{fst}` (`macros.tex:33`); `\rank`
  is unused.
- **8.12 [mech] Records:** `chapter4-plan.md` (outcomes of Phases 5–7), `rewrite-plan.md`, memory.
- **8.13 [mech] Full build:** 0 errors, 0 overfull boxes, 0 undefined references.

---

## 6. Fate of the labels most affected

| Label | Fate | Item |
|---|---|---|
| `def:arities`, `def:expressions`, `relative-monad` | restated over a set of kinds | 1.1–1.5 |
| `def:sorted-sets`, `def:kinds`, `prop:kinded-monad` | absorbed by Chapter 1 | 1.1, 1.15 |
| `lem:kleisli-coproducts`, `def:module`, `lem:currying`, `lem:instantiation` | moved to Chapter 1, with proofs | 1.7, 1.8 |
| `cor:kleisli`, `rem:ccc` | kept; restored | 1.10, 1.12 |
| `lem:telescope-pullback` | moved to §2.1 | 2.1 |
| `prop:trivial-fibrations`, `lem:shaped-fiberwise-surjection` | reduced to what is cited | 2.3, 2.5 |
| `def:subquotient`, `def:shaped-subquotient` | merged | 2.6 |
| `prop:rmnd-shaped` | remark | 2.7 |
| `lem:saturated-factorisation` | deleted | 2.8 |
| `lem:lifting` | generalised, moved to §2.3 | 2.11 |
| `def:hypothetical` | three classes of entries | 3.2 |
| `def:order`, the examples, `rem:non-examples` | moved to the framework chapter | 3.3, 3.13, 3.14 |
| `def:ctx-env` | replaced by classes and derived forms | 3.7 |
| `rem:uemura-rules` | proposition with the table | 3.11 |
| `fig:tos`, `def:tos` | corollary of the structural theorem | 3.19 |
| `lem:ctx-env` | deleted | 3.20 |
| `prop:inversion`, `cor:entries`, `prop:generation`, `prop:sorts-of-type`, `prop:sort-injectivity` | corollaries or remarks, proofs deleted | 3.21–3.23 |
| `prop:tos-admissible`, `fig:tos-admissible`, `rem:app` | the canonical rules | 3.24 |
| `def:model`, `def:ttos`, `prop:syn-model` | without i | 4.1, 4.5, 4.7 |
| `prop:minimality`, `cor:uniqueness` | shorter proof | 4.8 |
| `lem:pushforward` | facts (M2), (M3) in Chapter 3; the recursion goes | 4.4, 5.6 |
| `def:jdg-action`, `def:transport`, `def:pairs`, `def:restriction` | one definition | 5.3 |
| `lem:transfer`, `lem:yoneda-pushforward` | moved to §4.2 | 5.4, 5.5 |
| `prop:cl-cwr`, `prop:cl-pi-closed`, `lem:weakening`, `lem:cl-so` | one corollary, labels kept | 5.9 |
| `def:presheaf-model`, `lem:presheaf-model` | one model for every CwR; Lemma E in new form | 5.14, 5.15 |
| `lem:yoneda-so` | deleted | 5.14 |
| `prop:uniqueness`, `lem:uniqueness-so` | one proposition | 5.18 |
| `thm:free`, `thm:free-so` | one theorem | 5.19 |
| `lem:uemura-translation`, `cor:adequacy`, `prop:hogat-sogat` | one proposition | 6.4 |
| `rem:hogat-models`, lines 684 and 769 | replaced by the models section | 5.13, 6.9, 7.15 |

---

## 7. Fallbacks

- **Phase 0 fails or is postponed.** Q1 can still be carried out with the present proofs, which
  become shorter (no environment premises, no second alternative in `prop:generation`). Items 3.7,
  3.8, 3.11 then present the canonical rules as admissible rules and the comparison with Uemura as
  one direction; 3.18–3.24 are skipped; 6.4 is replaced by 6.7.
- **Only (F) fails.** (Sub) for typing judgements with equality taken from the typing presentation
  is the present `prop:generation`; inversion and injectivity keep their proofs.
- **Q1 is declined.** Phases 1, 2, 5, 6, 7, 8 do not depend on it, except for the simplifications
  noted in 5.7 and 3.14.

---

## 8. Not to be proposed again

From the two hand-off notes and the memory: the tower Cl_n(Σ) and rules indexed by depth; Π-closed
classes of representable maps ("fiddly"); arbitrary models of ToS^ω in the chapters on theories
(only `\Syn` and the presheaf model appear there); a second, "general" semantics; a CwR "presented"
by a list of judgements, cells, bipushouts; "sort-generated" models; propositions built into the
framework; the statement "HOGATs ⊆ SOGATs"; the embedding of 7.17 under the name "conservativity".

---

## 9. Working rules

Those of `chapter4-restructuring-handoff.md`, §9. In short: no edit without an explicit go; state
the plan and a page budget for a phase before writing it; never edit `macros.tex`, `preamble.tex`,
`dissertation.tex`, `references.bib`; draft in a scratch copy, build clean, check the checksum of
the real file before writing, keep the pre-edit copy; a long construction is a sketch in the text
and a full proof in the notes; commits only on request; the Lean development is out of scope.
