module
public import Resonant.RankOne.Differential

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {O : Opens ℝ}

structure Patch (B : Base N) (U : Family N) (i : ℕ) (O : Opens ℝ) (a b ε : ℝ) : Prop where
  reg : Interval B U ε
  times : (O : Set ℝ) ⊆ Ioo 0 ε
  frame : ∀ h ∈ O, Frame B U h i a b

def whole (B : Base N) (U : Family N) (i : ℕ) (s : ℝ) (z : ℝ × ℝ) :=
  profile B U i z.1 s z.2

def response (B : Base N) (U : Family N) (i : ℕ) (s : ℝ) (z : ℝ × ℝ) :=
  reducedG B U i z.1 s z.2

namespace Patch
variable (hs : Patch B U i O a b ε)
include hs

lemma sectionAt (ht : h ∈ O) : SectionAt B U i h := by
  have hf := hs.frame _ ht
  exact ⟨hf.margin.reg,⟨_,at_frame hf.margin hf.unit⟩,res_real hf.margin.reg⟩

lemma smooth (ht : h ∈ O) :
    ContDiffAt ℝ ∞ (level B U i) h ∧ ContDiffAt ℝ ∞ (vector B U i) h :=
  vector_smooth hs.reg (hs.times ht)
    ((O.isOpen.eventually_mem ht).mono fun _ h => (hs.frame _ h).margin) (hs.frame _ ht).oriented

lemma op_reg (ht : h ∈ O) : ContDiffAt ℝ ∞ (op B U i) h :=
  right_smooth (s := id) (f := potential B U) (l := level B U i) (g := vector B U i)
    (hs.sectionAt ht).line.choose_spec contDiffAt_id (potential_smooth hs.reg (hs.times ht))
    (hs.smooth ht).1 (hs.smooth ht).2

lemma joint (ht : h ∈ O) (hg : Valid B U i h s x) :
    ContDiffAt ℝ ∞ (whole B U i s) (h,x) ∧ ContDiffAt ℝ ∞ (response B U i s) (h,x) := by
  have hv := (hs.smooth ht).2.comp (f := Prod.fst) (h,x) contDiffAt_fst
  have he := (err_smooth hs.reg (hs.times ht)).comp (f := Prod.fst) (h,x) contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (whole B U i s) (h,x) :=
    wave_smooth (A := op B U i ∘ Prod.fst) (v' := vector B U i ∘ Prod.fst)
      (e := err B U ∘ Prod.fst) (f := Prod.snd) hg
      ((hs.op_reg ht).comp (h,x) contDiffAt_fst) hv he contDiffAt_snd
  exact ⟨hw,scalar_smooth ((hs.smooth ht).1.comp (h,x) contDiffAt_fst) hv he hw contDiffAt_snd⟩

lemma vec (n : ℕ) : Up.Curve O B n (vector B U i) :=
  vector_curve hs.reg hs.times hs.frame n

lemma forcing (n : ℕ) : Up.Curve O B n (err B U) :=
  trace_curve (F := residual B.d U) (fun _ ht => (hs.sectionAt ht).res)
    (fun _ ht _ hx => residual_joint (hs.reg _ (hs.times ht)) hx) n

lemma coeff (n : ℕ) : Up.Curve O B n (fun t => 1-potential B U t) := by
  apply trace_curve (F := fun t x => 1 - scalarPot B.d U t x)
  · intro t ht x
    exact congrArg (fun r : ℝ => 1-r) ((hs.reg t (hs.times ht)).eval x)
  exact fun _ ht _ hx => contDiffAt_const.sub
    (((potential_rep hs.reg (hs.times ht)).self_of_nhds ⟨_,hx⟩).1)
end Patch

lemma SectionAt.force (hs : SectionAt B U i h) (hg : Valid B U i h s x) :
    Forced (potential B U h) (profile B U i h s x)
      ((h^2)⁻¹ • (reducedG B U i h s x • vector B U i h -
        (err B U h + profile B U i h s x ^ 2))) := by
  rw [hs.reg.potential,acts_iff hs.reg.pos,smul_inv_smul₀ (pow_ne_zero _ hs.reg.pos.ne')]
  exact hs.acts hg

end Corner.RankOne
