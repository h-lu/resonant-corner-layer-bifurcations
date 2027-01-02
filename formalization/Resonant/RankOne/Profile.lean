module
public import Resonant.RankOne.Scope
public import Resonant.Reduce.Lift

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Quadratic
variable {s x : ℝ}

def profile (B : Base N) (U : Family N) (i : ℕ) (h s x : ℝ) :=
  wave s (op B U i h) (vector B U i h) (err B U h) x

def component (B : Base N) (U : Family N) (i : ℕ) (h s x : ℝ) :=
  correction s (op B U i h) (vector B U i h) (err B U h) x

def reducedG (B : Base N) (U : Family N) (i : ℕ) (h s x : ℝ) :=
  scalar (level B U i h) (vector B U i h) (err B U h) (profile B U i h s x) x

def Valid (B : Base N) (U : Family N) (i : ℕ) (h s x : ℝ) :=
  Good s (op B U i h) (drive (op B U i h) (vector B U i h) (err B U h) x)

structure SectionAt (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) : Prop where
  reg : At B U h
  line : ∃ r, LineAt h (potential B U h) (level B U i h) (vector B U i h) r
  res : Realizes B (residual B.d U h) (err B U h)

lemma Scope.section_at (hs : Scope B U R τ I L A₀) :
    ∀ᶠ i in R.l, SectionAt B U (I i) (point R τ i) := by
  filter_upwards [hs.frames,(time_down hs.time).eventually (err_eq hs.flat)] with i hi he
  exact ⟨hi.margin.reg,⟨_,at_frame hi.margin hi.unit⟩,he⟩

namespace SectionAt
variable (hs : SectionAt B U i h)
include hs

lemma unit : pair B (vector B U i h) (vector B U i h) = 1 := hs.line.choose_spec.unit

lemma pair_eq (hg : Valid B U i h s x) :
    pair B (vector B U i h) (profile B U i h s x) = x :=
  hs.line.choose_spec.amplitude (solves_graph hg)

lemma orth (hg : Valid B U i h s x) :
    pair B (vector B U i h) (component B U i h s x) = 0 := by
  change pair B (vector B U i h) (profile B U i h s x - x • vector B U i h) = 0
  rw [map_sub,map_smul,smul_eq_mul,hs.unit,hs.pair_eq hg,mul_one,sub_self]

lemma acts (hg : Valid B U i h s x) :
    Acts h hs.reg.spectrum.base (profile B U i h s x)
      (reducedG B U i h s x • vector B U i h - (err B U h + profile B U i h s x ^ 2)) :=
  hs.line.choose_spec.projected hs.reg.potential (solves_graph hg)

lemma solves (hg : Valid B U i h s x) (hg₀ : reducedG B U i h s x = 0)
    (hf : ClassicalField B.d f) (he : Realizes B f (profile B U i h s x)) :
    Solves B.d h (lift U h f) := by
  apply (compatible (A := hs.reg.spectrum) hs.res hf he).mpr
  have hi := hs.acts hg
  rwa [hg₀,zero_smul,zero_sub] at hi

lemma back (hf : Solves B.d h f) (he : Realizes B (diff U h f) w) :
    FixedGraph (op B U i h) (vector B U i h) (err B U h) (pair B (vector B U i h) w) w ∧
    scalar (level B U i h) (vector B U i h) (err B U h) w (pair B (vector B U i h) w) = 0 :=
  hs.line.choose_spec.back hs.reg.potential
    ((compatible (A := hs.reg.spectrum) hs.res (diff_classical hf hs.reg.field) he).mp
      (diff_solves hf))
end SectionAt

end Corner.RankOne
