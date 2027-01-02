module
public import Resonant.Envelope.Model

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


open Tangential.LineForm

def moment (F G : ℝ → Line) : Line := fun x => ∫ z, F x z * G x z

lemma Pulse.mem (hf : Pulse F) (x : ℝ) : MemLp (F x) 2 volume :=
  (hf.1 (-1)).bound.mem (mem_univ x)

lemma Pulse.pair (hf : Pulse F) (hg : Pulse G) (x : ℝ) :
    Integrable (fun z => F x z * G x z) := (hf.mem x).integrable_mul (hg.mem x)

lemma Pulse.moment (hf : Pulse F) (hg : Pulse G) : Smooth (moment F G) := by
  refine ⟨?_,fun x => by simp only [Envelope.moment,hf.2 x,hg.2 x]⟩
  have h₁ : ContDiff ℝ ∞ (load F) := contDiffOn_univ.mp ((hf.1 (-1)).bound.load_smooth isOpen_univ)
  have h₂ : ContDiff ℝ ∞ (load G) := contDiffOn_univ.mp ((hg.1 (-1)).bound.load_smooth isOpen_univ)
  have he : Envelope.moment F G = (fun x => ⟪load F x,load G x⟫_ℝ) := by
    funext x
    exact (inner_ae ((hf.1 (-1)).bound.ae (mem_univ x))
      ((hg.1 (-1)).bound.ae (mem_univ x))).symm
  rw [he]
  exact h₁.inner ℝ h₂

def first (M : Cylinder) : ℝ → Line := fun x z => M.first z x

def potential (M : Cylinder) : ℝ → Line := fun x z => 2*M.a x^2*M.first z x

lemma pot (hm : ModelSmooth M) (hf : Symbolic 2 (first M)) :
    Symbolic 2 (potential M) := by
  have H := Strip.frame hm
  exact hf.scale (a := fun x => 2*M.a x^2)
    ⟨contDiff_const.mul (H.sm.pow _),fun x => by simp only [H.per x]⟩

lemma coeff_eq (v : Normal) (M : Cylinder) :
    moment (row v.φ * potential M) (row v.φ) = betaZero v M := by
  funext x
  rw [moment,betaZero,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply,row,potential]
  ring

theorem beta (hv : Calibrated v) (hm : ModelSmooth M) (hf : Symbolic 2 (first M)) :
    Smooth (betaZero v M) := by
  rw [← coeff_eq]
  exact ((base hv).mul (pot hm hf)).moment (base hv)


end Corner.Envelope
