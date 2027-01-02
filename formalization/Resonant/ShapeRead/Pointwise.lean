module
public import Resonant.ShapeRead.Weights

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}

def joint (W : Plane → Wave) (r : ℝ × ℝ × ℝ × ℝ) :=
  W (r.1,r.2.1) r.2.2.1 r.2.2.2

theorem Valid.regular (h : Valid W) (z x : ℝ) :
    ContDiffAt ℝ ∞ (joint W) (0,0,z,x) := by
  let g := fun r : ℝ × ℝ × ℝ × ℝ => (r.2.1,r.1,r.2.2.1-z,r.2.2.2-x)
  have he : g (0,0,z,x) = 0 := by simp [g]
  have ht : ContDiffAt ℝ ∞ (sample W (z,x)) (g (0,0,z,x)) := by rw [he]; exact h.sample_at _
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hh : joint W = sample W (z,x) ∘ g := by
    funext r; simp [joint,sample,g]
  rw [hh]
  exact ht.comp _ hg.contDiffAt

lemma Valid.offset (h : Valid W) (p : Plane) (k l : ℕ) :
    ContDiffAt ℝ ∞ (fun q => Function.uncurry (wave W k l) (p+q)) 0 :=
  section_at (section_at (h.sample_at p) l) k

lemma Valid.weighted (h : Valid W) (p : Plane) (i j k l : ℕ) :
    |p.1|^j * ‖iteratedFDeriv ℝ i (Function.uncurry (wave W k l)) p‖ ≤
    bound * ‖iteratedFDeriv ℝ i (form (observe W) j k l) 0‖ := by
  have hh := ((readAt p).norm_iteratedFDeriv_comp_left
    (form_at h.smooth j k l) (n := i) (by simp)).trans
    (mul_le_mul_of_nonneg_right (readAt_le p) (norm_nonneg _))
  have he := ((h.formula p j k l).iteratedFDeriv ℝ i).eq_of_nhds
  rw [he] at hh
  change ‖iteratedFDeriv ℝ i ((Complex.I*p.1)^j •
    (fun q => Function.uncurry (wave W k l) (p+q))) 0‖ ≤ _ at hh
  rw [iteratedFDeriv_const_smul_apply ((h.offset p k l).of_le (by simp)),
    iteratedFDeriv_comp_add_left,add_zero,norm_smul,norm_pow,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

def size (G : Hub → H) (i j k l : ℕ) :=
  2^j * (bound * ‖iteratedFDeriv ℝ i (form G 0 k l) 0‖ +
    bound * ‖iteratedFDeriv ℝ i (form G j k l) 0‖)

theorem Valid.estimate (h : Valid W) (i j k l : ℕ) :
    WaveError (wave W k l) i j (size (observe W) i j k l) := by
  intro z x
  have hw : (1+|z|)^j ≤ 2^j*(1+|z|^j) := by
    rcases le_total |z| 1 with hz | hz
    · apply le_trans (pow_le_pow_left₀ (by positivity) (show 1+|z| ≤ 2 by linarith) j)
      exact le_mul_of_one_le_right (by positivity) (by simp)
    apply le_trans (pow_le_pow_left₀ (by positivity) (show 1+|z| ≤ 2*|z| by linarith) j)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [size,mul_assoc,add_mul,one_mul]
  have hb := h.weighted (z,x) i 0 k l
  rw [pow_zero,one_mul] at hb
  exact mul_le_mul_of_nonneg_left (add_le_add hb (h.weighted (z,x) i j k l)) (by positivity)

end Corner.ShapeRead
