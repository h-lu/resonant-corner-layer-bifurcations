module
public import Resonant.RankOne.Scale

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 95000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Y → X B} {l s : Y → ℝ} {x : Y} {m : ℕ∞ω}

lemma scale_smooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : Y → W}
    (hl : ContDiffAt ℝ m l x) (hg : ContDiffAt ℝ m G x) :
    ContDiffAt ℝ m (fun y => l y • G y) x := hl.smul hg

lemma post {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X B →L[ℝ] W) (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun y => A (f y)) x := A.contDiff.contDiffAt.comp x hf

lemma proj_smooth (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun y => proj (f y)) x :=
  by
    have h : ContDiffAt ℝ m (fun y => pair B (f y)) x :=
      post (W := X B →L[ℝ] ℝ) (pair B) hf
    exact h.smulRight hf

lemma remove_smooth (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun y => remove (f y)) x :=
  contDiffAt_const.sub (proj_smooth hf)

lemma multiplier_smooth (hf : ContDiffAt ℝ m f x) (hl : ContDiffAt ℝ m l x)
    (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y => multiplier (f y) (l y) (g y)) x :=
  by
    have hm : ContDiffAt ℝ m (fun y => ContinuousLinearMap.mul ℝ (X B) (1 - f y)) x :=
      post (B := B) (W := Operator B) (f := fun y => 1 - f y)
        (ContinuousLinearMap.mul ℝ (X B)) (contDiffAt_const.sub hf)
    have ha := scale_smooth (hl.sub (contDiffAt_const (c := (1:ℝ)))) (proj_smooth hg)
    exact hm.add ha

lemma shift_smooth (hf : ContDiffAt ℝ m f x) (hl : ContDiffAt ℝ m l x)
    (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y => shift (f y) (l y) (g y)) x :=
  contDiffAt_const.sub ((contDiffAt_const (c := S B)).clm_comp (multiplier_smooth hf hl hg))

lemma green_smooth (hv : IsolatedLine (f x) (l x) (g x) k)
    (hf : ContDiffAt ℝ m f x) (hl : ContDiffAt ℝ m l x) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y => green (f y) (l y) (g y)) x :=
  by
    have h : ContDiffAt ℝ m (fun y => (shift (f y) (l y) (g y)).inverse) x :=
      ContDiffAt.comp (g := fun T : Operator B => T.inverse) (f := fun y => shift (f y) (l y) (g y)) x
        (hv.invertible.contDiffAt_map_inverse (n := m)) (shift_smooth hf hl hg)
    exact h.clm_comp ((contDiffAt_const (c := S B)).clm_comp (remove_smooth hg))

lemma right_smooth (hv : LineAt (s x) (f x) (l x) (g x) r) (hs : ContDiffAt ℝ m s x)
    (hf : ContDiffAt ℝ m f x) (hl : ContDiffAt ℝ m l x) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y => right (s y) (f y) (l y) (g y)) x := by
  have hp := pow_ne_zero 2 hv.time.ne'
  exact scale_smooth ((hs.pow 2).inv hp) (green_smooth (l := fun y => l y / s y^2)
    hv.line hf (hl.div (hs.pow 2) hp) hg)
end

end Corner.RankOne
