module
public import Resonant.Smooth.GraphSmooth

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


namespace Definer
variable {q : Field N}

def flat (h : Definer d a e q) : Face (ℝ × E N) where
  L := -(fderiv ℝ q a).comp (ContinuousLinearMap.snd ℝ ℝ (E N))
  axis := (0,e)
  one := by
    change -fderiv ℝ q a e = 1
    rw [h.transv (h.smooth.differentiableAt (by simp)),neg_neg]

variable (h : Definer d a e q)

def fromPlane (z : ℝ × E N) : ℝ × E N :=
  (z.1, z.2 + a + (q (z.2 + a) + h.flat.L z) • e)

def toPlane (z : ℝ × E N) : ℝ × E N :=
  (z.1, z.2 - a - (q z.2 + h.flat.L (z.1,z.2-a)) • e)

lemma flat_apply (t : ℝ) (y) : h.flat.L (t,y) = -fderiv ℝ q a y := rfl

lemma from_center (t : ℝ) : h.fromPlane (t,0) = (t,a) := by
  simp [fromPlane,h.flat_apply,h.zero]
lemma to_center (t : ℝ) : h.toPlane (t,a) = (t,0) := by
  simp [toPlane,h.flat_apply,h.zero]

lemma from_level (z : ℝ × E N) : q (h.fromPlane z).2 = -h.flat.L z := by
  simp only [fromPlane,h.line]
  ring

lemma to_level (z : ℝ × E N) : h.flat.L (h.toPlane z) = -q z.2 := by
  rw [toPlane,h.flat_apply,map_sub,map_smul,smul_eq_mul,
    h.transv (h.smooth.differentiableAt (by simp)),h.flat_apply]
  ring

lemma right (z) : h.fromPlane (h.toPlane z) = z := by
  rw [fromPlane,h.to_level]
  change (z.1,(z.2-a-(q z.2+h.flat.L (z.1,z.2-a)) • e)+a+
    (q (z.2-a-(q z.2+h.flat.L (z.1,z.2-a)) • e+a) + -q z.2) • e) = _
  generalize q z.2 + h.flat.L (z.1,z.2-a) = c
  rw [show z.2-a-c • e+a = z.2+(-c) • e by rw [neg_smul]; abel,
    h.line,show q z.2 - -c + -q z.2 = c by ring,neg_smul,neg_add_cancel_right]
  
lemma from_c (hd : Geometry d) (t) :
    ∀ᶠ z in 𝓝 (t,(0:E N)), ContDiffAt ℝ ∞ h.fromPlane z := by
  have ht : Tendsto (fun y : ℝ × E N => y.2 + a) (𝓝 (t,0)) (𝓝 a) := by
    simpa using (show Continuous (fun y : ℝ × E N => y.2 + a) by fun_prop).tendsto (t,0)
  filter_upwards [ht.eventually (h.around hd)] with z hz
  exact contDiffAt_fst.prodMk ((contDiffAt_snd.add contDiffAt_const).add
    (((hz.comp z (contDiffAt_snd.add contDiffAt_const)).add
      h.flat.L.contDiff.contDiffAt).smul contDiffAt_const))

lemma to_c (hd : Geometry d) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t,a), ContDiffAt ℝ ∞ h.toPlane z := by
  filter_upwards [(continuous_snd.tendsto (t,a)).eventually (h.around hd)] with z hz
  exact contDiffAt_fst.prodMk ((contDiffAt_snd.sub contDiffAt_const).sub
    (((hz.comp z contDiffAt_snd).add
      (h.flat.L.contDiff.contDiffAt.comp z
        (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)))).smul contDiffAt_const))

lemma into (hd : Geometry d) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t,(0:E N)), z ∈ h.flat.pos → (h.fromPlane z).2 ∈ d.Ω := by
  have ht := (h.from_c hd t).self_of_nhds.continuousAt.snd.tendsto
  rw [h.from_center] at ht
  filter_upwards [ht.eventually h.side] with z hz hy
  rw [hz,h.from_level,neg_lt_zero]
  exact hy

lemma out (hd : Geometry d) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t,a), z.2 ∈ d.closed → h.toPlane z ∈ h.flat.above := by
  filter_upwards [(h.to_c hd t),(continuous_snd.tendsto (t,a)).eventually
    h.side.eventually_nhds,(continuous_snd.tendsto (t,a)).eventually (h.around hd)] with z _ hs hc hy
  change 0 ≤ h.flat.L (h.toPlane z)
  rw [h.to_level,neg_nonneg]
  by_contra! hh
  exact (mem_closure_iff_frequently.mp hy) ((hs.and (hc.continuousAt.eventually
    (Ioi_mem_nhds hh))).mono fun y h₁ h₂ => (h₁.1.mp h₂).not_ge (le_of_lt h₁.2))

end Definer

end Corner.Up

