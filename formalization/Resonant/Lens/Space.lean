module
public import Resonant.Lens.Scale

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


def spaceD (e : E N) (f : Piece N) : Piece N := fun a D h => df (f a D h) e
def lapPiece (f : Piece N) : Piece N := fun a D h => Lap (f a D h)
def euler (f : Piece N) : Piece N := fun a D => actD none (f a D)
def logPiece (k : ℕ) (f : Piece N) : Piece N := fun a D => logs k (f a D)

lemma diff_view (p : Probe M) (L : ℝ) (z : Box N)
    (hf : DifferentiableAt ℝ (p.view L f) z)
    (hg : DifferentiableAt ℝ (p.read f) (p.move L z)) (e : E N) :
    fderiv ℝ (p.view L f) z (0,0,e) = p.h^L * p.view L (spaceD e f) z := by
  let a := p.c.run (p.t+z.2.1)
  let h := p.h*Real.exp z.1
  let x := p.x + p.h^L • z.2.2
  have hd : DifferentiableAt ℝ (f a p.D h) x := hg.comp x (f := fun y =>
    (h,p.t+z.2.1,y)) ((differentiableAt_const _).prodMk
      ((differentiableAt_const _).prodMk differentiableAt_id))
  have hi := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2.2).prodMk
    ((hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id _))
  have hj := ((hasFDerivAt_id (𝕜 := ℝ) z.2.2).const_smul (p.h^L)).const_add p.x
  have hh := hd.hasFDerivAt.comp (f := fun y => p.x+p.h^L • y) z.2.2 hj
  have eq := (hf.hasFDerivAt.comp z.2.2 hi).unique hh
  have he := DFunLike.congr_fun eq e
  change fderiv ℝ (p.view L f) z (0,0,e) = fderiv ℝ (f a p.D h) x (p.h^L • e) at he
  rw [he,map_smul]
  rfl

lemma euler_view (p : Probe M) (L : ℝ) (z : Box N)
    (hf : DifferentiableAt ℝ (p.view L f) z)
    (hg : DifferentiableAt ℝ (p.read f) (p.move L z)) :
    fderiv ℝ (p.view L f) z (1,0,0) = p.view L (euler f) z := by
  let a := p.c.run (p.t+z.2.1)
  let h := p.h*Real.exp z.1
  let x := p.x + p.h^L • z.2.2
  have hd : DifferentiableAt ℝ (fun r => f a p.D r x) h := hg.comp h
    (f := fun r => (r,p.t+z.2.1,x)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hi := (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hj := (Real.hasDerivAt_exp z.1).const_mul p.h
  have eq := (hf.hasFDerivAt.comp_hasDerivAt z.1 hi).unique (hd.hasDerivAt.comp z.1 hj)
  exact eq.trans (mul_comm ..)

lemma Cost.near (h : Cost b L A f) (i : ι) :
    ∀ᶠ z in 𝓝 (0:Box N), DifferentiableAt ℝ ((b i).view L f) z ∧
      DifferentiableAt ℝ ((b i).read f) ((b i).move L z) := by
  have hd := ((h.smooth i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hc : Tendsto ((b i).move L) (𝓝 0) (𝓝 (b i).loc) := by
    simpa [ContinuousAt] using ((b i).move_reg L).continuous.continuousAt (x := 0)
  filter_upwards [hc.eventually hd] with z hz
  have hh := hz.differentiableAt (by simp)
  exact ⟨hh.comp _ (((b i).move_reg L).differentiable (by simp) z),hh⟩

end Corner.Lens
