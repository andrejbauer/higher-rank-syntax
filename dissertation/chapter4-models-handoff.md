# Chapter 4, a section on models: hand-off note

Written 2026-12-04. This note describes additions to Chapter 4 ("Theories") of the dissertation
that were discussed with the author on 2026-12-04. It is for an agent that has not seen that
conversation.

**Status.** Nothing has been changed in any file. The author has said that parts A and B below
should be added ("we should show that Mod(Sigma) is compactly generated and … discuss the left
adjoint. We should also include the concrete description and worked-out examples."). Part C was
discussed and is **proposed, not decided**. Neither is a go to write: see "Working rules" (§8).

---

## 1. What you are looking at

| File | Role |
|---|---|
| `dissertation/chapters/theories.tex` | Chapter 4 (796 lines); the additions go at its end |
| `dissertation/notes/theories-full.tex` | Full copy of Chapter 4 with complete proofs; not built with the dissertation |
| `dissertation/chapters/initiality.tex` | Chapter 3; `def:model` (line 55), the polynomial functor P_ϖ (line 33) |
| `dissertation/chapters/raw-syntax.tex` | Chapter 1; the relative monad 𝔼, `cor:kleisli` |
| `dissertation/chapter4-plan.md` | The plan under which Chapter 4 was written; record outcomes there |
| `dissertation/chapter4-restructuring-handoff.md` | A separate, undecided proposal to restructure §4.3–4.5 (see §7) |

Line numbers below are valid for these checksums; otherwise locate by label.

    b8af3c8dfa7b3112b1f50204981bc98b  dissertation/chapters/theories.tex
    097ccc4d5ade6c0c1b6d52f9b9e759e3  dissertation/notes/theories-full.tex

Results of Chapter 4 that the additions use (printed numbers in brackets):

- `def:tt-model` [4.20]: a model of a type theory 𝒯 (a small CwR) is a category S with a terminal
  object and a morphism of CwRs M : 𝒯 → DFib_S; morphisms satisfy Beck–Chevalley at representable
  maps; Mod(𝒯) is a (2,1)-category. This is Uemura's Defs. 3.2.4–3.2.5.
- `thm:uemura-initial` [4.21]: the initial model I(𝒯).
- `prop:cl-cwr` [4.31], `prop:cl-pi-closed` [4.32]: Cl(Σ) is a small Π-closed CwR.
- `lem:weakening` [4.33]: σ : Σ₁ → Σ₂ in Syn gives a morphism of CwRs σ^* : Cl(Σ₂) → Cl(Σ₁).
- `def:hogat-model` [4.36, line 484]: Mod(Σ) ≔ Mod(Cl(Σ)). `thm:hogat-initial` [4.37].
- `thm:free` [4.39]: Cl(Σ′.A) = Cl(Σ′)⟨⟨A⟩⟩; for every Π-closed CwR 𝒟,
  CwR(Cl(Σ′.A), 𝒟) ≃ CwR(Cl(Σ′), 𝒟) ⋉ j_A.
- `lem:yoneda-pushforward` [4.40].
- Line 633: for a small category 𝒞, 𝒞̂ is Psh(𝒞) with **all** morphisms representable, a Π-closed CwR.
- `def:cl-so` [4.46]: for Σ of order 2, Cl_so(Σ) ⊆ Cl(Σ) is the full subcategory on the
  environments of order ≤ 1; ι_Σ is the inclusion. `thm:free-so` [4.50]: the same equivalence as
  `thm:free`, for Cl_so and **every** CwR 𝒟.
- `cor:pi-closure` [4.52]: ι_Σ is a Π-closure: for every Π-closed 𝒟, restriction along ι_Σ is an
  equivalence CwR(Cl(Σ), 𝒟) → CwR(Cl_so(Σ), 𝒟).
- `ex:one-sort` [4.53]: Σ = (A : type); Cl_so(Σ) is not Π-closed.
- `cor:adequacy` [4.55], `prop:hogat-sogat` [4.56]: Cl_so(Σ) ≃ Cl^U(T), Uemura's syntactic CwR.
- `thm:reduction` [4.59]: every HOGAT Σ has σ : Σ_so → Σ with Σ_so of order 2 and σ^* an equivalence.

What is missing, and why it matters. The chapter defines models (`def:hogat-model`) and never says
what one is. It never says that Mod(Σ) is compactly generated, which is the reply to Uemura's
objection to closing representable maps under pushforward (his Rem. 3.2.12). For Σ of order 2 it
has two notions of model, of Cl_so(Σ) (Uemura's models of the SOGAT) and of Cl(Σ), and relates them
only in one sentence after `cor:pi-closure` (line 684) and in the closing paragraph of §4.6
(line 769).

## 2. Shape of the addition

A new last section, `\section{Models}`, after §4.6, about 3 to 3½ printed pages, in three parts.
Full proofs go to `notes/theories-full.tex`. The placement is a proposal (question 1 of §9).

Terminology proposed for the section (question 2 of §9): for Σ of order 2, a *second-order model*
of Σ is a model of Cl_so(Σ), and Mod_so(Σ) ≔ Mod(Cl_so(Σ)); "model of Σ" keeps the meaning of
`def:hogat-model`. In conversation the author says "full model" for the latter; avoid "full" in
the text, where it also qualifies functors and subcategories.

## 3. Part A: the category of models (decided: to be added)

**Proposition A1 (compact generation).** For every HOGAT Σ, the (2,1)-category Mod(Σ) is compactly
generated, and the inclusion Mod(Σ) → Fun(Cl(Σ)^▷, Cat) is conservative and preserves limits and
filtered colimits. In particular Mod(Σ) has limits and colimits.

*Proof.* Uemura's Prop. 5.2.1, applied to the small CwR Cl(Σ) (`prop:cl-cwr`). ∎

Say in the text why Π-closedness does no harm. Verified in the thesis on 2026-12-04:

- Prop. 5.2.1: "For any type theory T, the (2,1)-category Mod(T) is compactly generated. Moreover,
  the inclusion functor Mod(T) → Fun(T^▷, Cat) is conservative and preserves limits and filtered
  colimits." A type theory is a small CwR (Def. 3.2.3); there is no further hypothesis.
- Its proof lists five conditions on a functor M : T^▷ → Cat. Item 4: M(u) has a right adjoint for
  every representable u. Item 5: M(u_* z) ≅ M(u)_* M(z) for representable u. "The key idea is that
  the pushforward M(u)_* here is defined by the pullback along the right adjoint of M(u)
  (Proposition 3.1.17), and thus Item 5 is essentially a condition for the preservation of finite
  limits."
- Rem. 3.2.12 objects to locally cartesian closed type theories because "functors preserving
  pushforwards need not form a compactly generated category".

So the point to make: in Cl(Σ) pushforwards are still taken only along representable maps
(projections of contexts). Π-closedness makes more maps of the theory representable, which gives
more instances of Item 4; it asks a model to preserve no pushforward along a non-representable map.
It is a property of the theory, not a demand on DFib_S (which is not Π-closed, `rem:hogat-models`).

**Proposition A2 (change of theory).** Let G : 𝒯 → 𝒯′ be a morphism of type theories. Restriction
G^* : Mod(𝒯′) → Mod(𝒯), (S, M) ↦ (S, M ∘ G), preserves limits and filtered colimits. Hence it has a
left adjoint G_!, which preserves compact objects, and G_! I(𝒯) ≃ I(𝒯′).

*Proof.* G^* is well defined on morphisms because G preserves representable maps, so
Beck–Chevalley at the representable maps of 𝒯′ gives it at those of 𝒯. Precomposition with G^▷ is
a functor Fun(𝒯′^▷, Cat) → Fun(𝒯^▷, Cat) that preserves limits and colimits and restricts to G^*.
By Prop. 5.2.1 the inclusion of Mod(𝒯′) preserves limits and filtered colimits, and that of
Mod(𝒯) preserves them and is conservative, hence reflects them. Uemura's Thm 2.3.16 (adjoint
functor theorem: between compactly generated categories, "F has a left adjoint preserving compact
objects" iff "F preserves limits and filtered colimits") gives G_!. Left adjoints preserve initial
objects. ∎

I did not find A2 stated in the thesis (his Cor. 5.2.12 gives only the functoriality of
T ↦ Mod(T)); present it as a consequence of 5.2.1 and 2.3.16, not as a citation.

Instances to state after A2, in this order:

1. σ : Σ₁ → Σ₂ in Syn gives (σ^*)^* : Mod(Σ₁) → Mod(Σ₂): a model of Σ₁ is a model of Σ₂ by reading
   the symbols of Σ₂ through σ. Its left adjoint is the free model of Σ₁ on a model of Σ₂. For the
   projection p_A : Σ′.A → Σ′ this is the free adjunction of the sort, element or axiom A.
2. If σ^* is an equivalence, so is (σ^*)^*: Mod(Σ) ≃ Mod(Σ_so) for the reduction of `thm:reduction`.
   One clause only: on 2026-12-03 the author dropped a corollary saying this as obvious.
3. ι_Σ for Σ of order 2: this is part C.

## 4. Part B: models, concretely (decided: to be added)

**Lemma B1 (elements of a pushforward).** Let f : Y → X be a representable natural transformation
of presheaves on S and g : Z → Y a natural transformation. Then

    (f_* Z)(Γ) ≅ { (x, z) | x ∈ X(Γ), z ∈ Z(Γ.x), g(z) = ν_x },   (x, z)[σ] = (x[σ], z[σ^{+x}]),

with Γ.x, ν_x as in `def:representable`. This is Uemura's Prop. 3.1.17 unwound; for f = ϖ it is
the polynomial functor P_ϖ of §3.1 (Awodey). Read for a model M, an environment Φ, a context Δ
over Φ and a sort K over Φ.Δ: an element of M(Φ.[Δ]K) over Γ is a pair (φ, k) with φ ∈ M(Φ)(Γ) and
k an element of M(K) over Γ.Δ_φ, the extension of Γ by Δ at φ. **Binding is context extension.**

**Proposition B2 (models, slot by slot).** Let S be a category with a terminal object, small for a
suitable universe.

1. For a HOGAT Σ′.A of order 2, a second-order model of Σ′.A over S is the same as a second-order
   model M of Σ′ over S with an inhabitant of M(j_A) in DFib_S (`thm:free-so` at 𝒟 = DFib_S).
2. For every HOGAT Σ, a morphism of CwRs Cl(Σ) → DFib_S is the same as a morphism of CwRs
   Cl(Σ) → Ŝ that sends the projection of every context to a representable natural
   transformation; and CwR(Cl(Σ′.A), Ŝ) ≃ CwR(Cl(Σ′), Ŝ) ⋉ j_A (`thm:free` at 𝒟 = Ŝ).

*Proof of 2.* DFib_S and Ŝ have the same underlying category, and a pushforward along a
representable map of DFib_S is a pushforward in Psh(S); so the two notions differ only in the
preservation of representable maps, which are the maps isomorphic to projections of contexts. ∎

Unwinding to display once, as a table or a list (`def:judgements`, `def:entry-judgement`): for the
last entry A = [Θ]C, an inhabitant of M(j_A) is

| C | inhabitant |
|---|---|
| Type | a presheaf over M(Θ): a set for every Γ and θ ∈ M(Θ)(Γ), with reindexing |
| type | the same, with context extension Γ.S(θ) (a representable map into M(Θ)) |
| a sort B | a section: an element of M(B) over every (Γ, θ), natural in Γ |
| l =_B r | the equation M(l)(θ) = M(r)(θ) for every (Γ, θ) |

and M(Θ)(Γ) is the set of tuples given by B1. In words for item 2: a model of Σ is a slot-by-slot
interpretation of Σ in presheaves over S in which every context is representable.

Morphisms of models in the examples: a functor between the bases that preserves the terminal
object, with maps on the sorts that commute with the operations, preserving the context
extensions up to isomorphism (`def:beck-chevalley`). Whether to prove a slot-by-slot statement for
morphisms is open; a route is in C3.

**Worked examples.** Three are proposed (question 3 of §9). Each is an `example` environment.

*Example B3: one sort, Σ = (A : type), continuing `ex:one-sort`.*

- A second-order model over S is an object a such that the products Γ × a exist: M(A) ≅ よ(a) with
  a ≔ 1.A, and Γ.A = Γ × a. Morphisms: functors preserving the terminal object, a, and products
  with a. The initial one is (FinSet^op, 1), as in `ex:one-sort`.
- The context c = (f : [x : A] A) is sent to the presheaf Γ ↦ S(Γ × a, a). So a model of Σ is such
  an (S, a) in which the exponential a^a exists, with the products Γ × a^a, and likewise a^X for
  every finite product X of objects obtained in this way. Every cartesian closed category with an
  object is one.
- The base of the initial model of Σ is Kl(𝔼)^op, the contexts and substitutions of Chapter 1, and
  M(A)(Δ) = Expr(Δ): **the initial model of (A : type) is the raw syntax of Chapter 1.** By
  `cor:kleisli` its base is the category of contexts of the simply typed λ-calculus over one base
  type modulo βη, which is the free cartesian closed category on one object
  (Altenkirch–Chapman–Uustalu, Ex. 2.15; the commented-out `rem:ccc` at `raw-syntax.tex:564` has a
  proof sketch). So ι_! of part C sends the free category with finite products on one object to the
  free cartesian closed one.
- A morphism of second-order models between models of Σ that is not a morphism of models of Σ:
  S = Set^→ (functors from the arrow category 0 → 1 to Set), a = (1 → 2), S′ = Set, a′ = 1,
  F = evaluation at 0. F preserves limits, so products with a; but F(a^a) = Nat(a, a) has two
  elements and (a′)^{a′} has one.

*Example B4: dependent type theory, `ex:dtt` [4.6].*

- Over (ty : Type, tm : [A : ty] type) a second-order model is a natural model: presheaves Ty, Tm
  and a representable Tm → Ty (Uemura, Ex. 3.2.6).
- By B1, the hypotheses (A, B) of Π are interpreted by P_ϖ(Ty)(Γ) = {(A, B) | A ∈ Ty(Γ),
  B ∈ Ty(Γ.A)} and those of λ by P_ϖ(Tm). So Π : P_ϖ(Ty) → Ty, λ : P_ϖ(Tm) → Tm, and ap, β, η say
  that the square of λ over Π is a pullback: a natural model with Π-types (Awodey, Prop. 8; Uemura,
  Ex. 3.2.7; the same square as `def:model`(2)).
- Every context of Cl(Σ) is isomorphic to a context of order 0: (f : [x : tm(A)] tm(B(x))) ≅
  (g : tm(Π(A, B))) by λ and ap (`lem:naming`(1), `ex:function-sorts`), and then by induction on
  the order, isomorphic hypotheses giving isomorphic entries as in the proof of `thm:reduction`.
  Hence ι_Σ is an equivalence and Mod(Σ) ≃ Mod_so(Σ): **for a type theory with Π-types and η the
  models of the HOGAT are the usual ones.** This is my derivation; it is not in the text or the
  notes.

*Example B5: an operator of order 3.* Two candidates; the first is shorter, the second answers
Uemura's Rem. 3.2.12 and Gratzer–Sterling directly.

- *Effect handlers, `ex:handlers` [4.14].* val and comp are declared in type over no hypotheses,
  so M(val) ≅ よ(V), M(comp) ≅ よ(C), Γ.val = Γ × V. The continuation context (k : [y : val] comp)
  is Γ ↦ S(Γ × V, C); in a model it is represented by the exponential C^V. By naturality in Γ the
  slots are morphisms

      ret : V → C,   op : V × C^V → C,   handle : C × C^V × C^{V × C^V} → C,

  with handle(ret(v), r, h) = r(v) and handle(op(v, k), r, h) = h(v, λy. handle(k(y), r, h)). In
  Set: C the trees μX. V + V × X^V and handle defined by recursion. State also the context form,
  handle_Γ : Comp(Γ) × Comp(Γ.val) × Comp(Γ.val.(k : [y : val] comp)) → Comp(Γ).
- *W-types, `ex:w-types` [4.11].* Over a natural model: W(A, B) ∈ Ty(Γ); sup(a, f) for a ∈ Tm(Γ, A)
  and f an element of W(A, B) over Γ.B[a]; and the premise d of wrec is an element over
  Γ.A.(f : [y : B] W).(h : [y : B] C(f(y))), a context with two function variables, where
  morphisms Δ → Γ.A.(f : [y : B] W) are triples (γ, a, f) with f ∈ Tm(Δ.B[γ, a], W). The axiom
  reindexes d along the morphism given by a, f and {y} wrec(C, d, f(y)). In a natural model with
  Π-types this context is Γ.A.Π(B, W).Π(B, C(…)), the usual rule (`ex:function-sorts`). The
  reindexings must be written with the conventions of the text (σ^{+A}, ⟨σ, t⟩, p_A, ν_A).

## 5. Part C: second-order models and models (proposed, not decided)

Throughout, Σ has order 2 and ι = ι_Σ. Restriction is ι^* : Mod(Σ) → Mod_so(Σ).

**Proposition C1 (extension to presheaves).** Let (S, M) be a second-order model of Σ, S small.
There is a morphism of CwRs M̃ : Cl(Σ) → Ŝ with M̃ ∘ ι ≅ M, unique up to unique isomorphism.

*Proof.* M is a morphism of CwRs Cl_so(Σ) → Ŝ, and Ŝ is Π-closed: `cor:pi-closure`. ∎

M̃ interprets the environments of every order as presheaves over S. On a metavariable type whose
context is representable it is B1; otherwise an element is a section over a presheaf that is not
representable. M̃ is a tool. **Do not present it as a second notion of model**: the author rejected
"general or Henkin semantics as a second semantics" in November.

**Definition.** (S, M) *has function contexts* if M̃ sends the projection of every context to a
representable natural transformation.

**Proposition C2 (models are second-order models with a property).** (S, M) is isomorphic to ι^*N
for a model N of Σ over S iff it has function contexts. Then N ≅ M̃, and N is unique up to unique
isomorphism.

*Proof.* If M̃ preserves representable maps, it is a morphism of CwRs into DFib_S (B2(2)), and
M̃ ∘ ι ≅ M. Conversely N is a morphism of CwRs into Ŝ that restricts to M, so N ≅ M̃ by C1. ∎

**Proposition C3 (morphisms).** For models N, N′ of Σ, a morphism ι^*N → ι^*N′ of second-order
models is the restriction of a morphism N → N′ iff it satisfies Beck–Chevalley at the projections
of all contexts, and then of exactly one. So ι^* is faithful; it is not full (Example B3).

*Proof route, not checked.* Uemura's Prop. 5.2.10 with Ξ the arrow category identifies the
morphisms of models over F : S → S′ with CwR(𝒯, DFib(Fun([1], Cat))_F). The underlying category of
that CwR is the category of triples (X, X′, X → F^*X′), presheaves on the collage of F, hence
locally cartesian closed; apply `cor:pi-closure` to it with all maps representable, as in C1–C2.
Its representable maps are defined in his Def. 5.2.6 and Lemma 5.2.8. Fallback: faithfulness has a
direct proof by the generation argument of `prop:uniqueness`; state only that and C2.

**Corollary C4 (when the two notions agree).**

1. If S is locally cartesian closed, DFib_S is Π-closed, so every second-order model over S is a
   model of Σ. *Proof.* For representable f : Y → X, g : Z → Y and x ∈ X(Γ), with x^*f ≅ よ(p) and
   the pullback of g ≅ よ(q): x^*(f_* g) ≅ (よp)_*(よq) by Beck–Chevalley in Psh(S), and this is
   よ(p_* q) by `lem:yoneda-pushforward`.
2. If every context is isomorphic to one of order 0, ι is an equivalence (Example B4).
3. The initial second-order model of (A : type) has no function contexts (`ex:one-sort`).

**Proposition C5 (free model).** ι^* has a left adjoint ι_! (A2). It preserves the initial model:
ι_! I(Cl_so(Σ)) ≃ I(Cl(Σ)). The unit at the initial model is the morphism
I(Cl_so(Σ)) → ι^* I(Cl(Σ)) whose base functor is the inclusion of the contexts of order 0 into all
contexts; it is fully faithful on bases and bijective on elements, because ι is fully faithful.

This replaces the sentence at line 684 ("the initial model of Cl_so(Σ) is that of Cl(Σ) restricted
to the contexts of order 0").

Say also what is **not** true or not known:

- The adjunction is not a reflection. For Σ = (A : type) and the initial model I of Σ,
  ι_! ι^* I ≄ I: there are two non-isomorphic morphisms of second-order models ι^*I → ι^*(Set, 1),
  the canonical one and the canonical one into (Set^→, (1 → 2)) followed by evaluation at 0.
- No description of ι_! M is known beyond the initial model.
- Whether the unit M → ι^* ι_! M is fully faithful on bases and bijective on elements for every M
  is open.

**Optional C6 (embedding).** Every second-order model (S, M) has a morphism into ι^*(S⁺, M⁺), for a
model (S⁺, M⁺) of Σ, that is fully faithful on bases and bijective on elements. This is
`prop:completion` of the notes (line 900), which the author removed from the text on 2026-12-03.
It makes the unit of C5 faithful on bases and injective on elements. The model S⁺ built there is
not the free one: over `ex:one-sort` it has two endomorphisms of c, the initial model of Σ has
infinitely many. Restore it only if the author says so (question 4), and never under the name
"conservativity", which they rejected for this statement.

**Every order.** For a HOGAT Σ of any order, Mod(Σ) ≃ Mod(Σ_so) (`thm:reduction`), so a model of Σ
is a second-order model of Σ_so with function contexts, whatever naming was chosen. One sentence.

## 6. Changes to existing text that follow

- `def:hogat-model` (line 484) or `rem:hogat-models` (line 498): a forward reference to the new
  section; for order 2, say here that this is not Uemura's notion of model.
- Line 684, the sentence on initial models: replaced by C5, or kept as a pointer.
- Line 769, the closing paragraph of §4.6: shorten to what concerns the reduction and point to
  part C for the models.
- Line 43, the chapter introduction: it stops at §4.4 today; mention §4.5 to §4.7.

## 7. Dropped ideas and neighbouring proposals

- **Π-closed classes of representable maps** (an earlier version of this plan compared
  CwR(Cl(Σ), 𝒟) with CwR(Cl_so(Σ), 𝒟) for an arbitrary CwR 𝒟 through them). The author: "seems
  fiddly". Not needed: for models the target DFib_S lies in Ŝ, and `cor:pi-closure` at Ŝ does the
  work. Do not reintroduce them.
- Also rejected earlier, not to be proposed: the tower Cl_n(Σ); arbitrary models of ToS^ω in
  Chapter 4 (only Syn and the presheaf model appear there); a second, "general" semantics.
- `chapter4-restructuring-handoff.md` (undecided) merges or moves `thm:free-so`, `lem:yoneda-so`,
  `lem:transfer`. This section cites `cor:pi-closure`, `thm:free`, `thm:free-so`, `prop:cl-cwr`,
  `lem:weakening`, `lem:yoneda-pushforward`, `thm:reduction`, the two initial-model theorems and
  the examples. If both are accepted, restructure first. That note's §8 describes the earlier
  version of this plan; this note supersedes it.

## 8. Working rules for this author

The same as §9 of `chapter4-restructuring-handoff.md`. In short:

- **No edits without an explicit go.** State the plan for the accepted items first, with a page
  budget; the author starts each pass by word.
- **Never edit** `macros.tex`, `preamble.tex`, `dissertation.tex`, `references.bib`. New macros go
  in the `\providecommand` block at the top of the chapter; give bib entries in chat.
- **Pass routine** (`chapter4-plan.md` §7): draft in a scratch copy; build with 0 errors, 0
  overfull boxes, 0 undefined references; check the checksum of the real file before writing,
  since the author and other sessions edit it; keep the pre-edit copy; report; record the outcome
  in `chapter4-plan.md`.
- **Style.** Terse statements with every symbol introduced in the statement; definitions name each
  defined set and use formulas; a long construction is a sketch in the text and a full proof in
  the notes; routine computations go in remarks; never credit a result to what holds by
  definition.
- **Notation.** "Order", never "rank". Cl^U(T) (`\ClU`) for Uemura's syntactic CwR. Object-level
  slots are never named `\lam`, `\app`, `\ev`.
- Commits only on request. The Lean development is out of scope.

## 9. Verification status and open questions

Checked by hand on 2026-12-04, not refereed, nothing written in LaTeX or built:

- A1, A2 against the text of the thesis (items quoted in §3); the proof of A2.
- B2(2), C1, C2: the three-line proofs above.
- C4(1); the counterexample in B3 (exponentials in Set^→ computed by Nat(I(i, −) × X, Y)); the
  failure of reflection in C5.
- B3: second-order models as (S, a); the identification of the base of the initial model with
  Kl(𝔼)^op (terms over a context are the well-typed applications, `prop:generation`; with one sort
  of type and no dependency, typing is arity-correctness).
- B4: the isomorphism of every context with one of order 0, in outline only.
- The handler morphisms of B5 by naturality in Γ.

Not checked: C3 by the route given; the displays of the W-example with exact reindexings; the
notes' proof of `prop:completion` was read once, with no error found.

Item numbers in Uemura's thesis used here and verified in the text: Defs. 2.3.9, 3.2.3–3.2.5,
5.2.6; Thms 2.3.16, 5.4.4; Props. 3.1.17, 5.2.1, 5.2.10, 5.3.3; Lemma 5.2.8; Exs. 3.2.6, 3.2.7;
Rems. 3.2.11, 3.2.12; Cor. 5.2.12. The thesis is at
`https://pure.uva.nl/ws/files/62028111/Thesis.pdf`; `pdftotext` extracts it.

Questions for the author:

1. Placement: one new §4.7 "Models", or parts A and B in §4.3 after `def:hogat-model` and part C
   in §4.5?
2. Terms: "second-order model of Σ", Mod_so(Σ), "has function contexts".
3. Examples: B3 and B4 and which of the two in B5, or both.
4. Part C: which of C1–C5 to include; whether C6 returns.
5. C3: prove through Uemura's Prop. 5.2.10, or state faithfulness only.
