module
public import Resonant.Concentration.Kernel
public import Resonant.Counting.Energy
public import Resonant.Zoom.Gain
public import Resonant.Zoom.Peak

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}

lemma lap_eq (p : Lower d U c C h) (hm : Mode d h (U h) a φ) (hx : x ∈ d.closed) :
    h^2 * Lap φ x = (Z d U h x - a)*φ x := by
  have hp := p.pos
  refine Nonlinear.eq_closed p.geom (continuousOn_const.mul (lap_cont hm.1.1))
    ((p.potential.sub continuousOn_const).mul (cont hm.1)) ?_ hx
  filter_upwards [ae_restrict_mem p.geom.isOpen.measurableSet] with z hz
  change h^2*Lap φ z = (Z d U h z-a)*φ z
  have he := hm.2.2 z hz
  rw [P,Lin,div_eq_iff hp.ne'] at he
  rw [Z]
  field_simp
  linarith

def Growth (d : Data N) (h : ℝ) (φ : Field N) (M : ℝ) (x : E N) :=
  ∀ z, x+h • z ∈ d.closed → |φ (x+h • z)| ≤ M * price z * |φ x|

lemma global_peak (p : Lower d U c C h) (hm : Mode d h (U h) a φ)
    (hx : x ∈ d.closed) (hf : φ x ≠ 0)
    (he : ∀ z ∈ d.closed, |φ z| ≤ |φ x|) :
    Z d U h x ≤ a ∧ Growth d h φ 1 x := by
  constructor
  · have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h)
      (Zoom.peak_product p.geom hx hm.1 he)
    rw [mul_left_comm,lap_eq p hm hx] at hl
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_left (by linarith only [hl] :
      (Z d U h x-a) * φ x^2 ≤ 0) (sq_pos_of_ne_zero hf)
  intro z hz
  rw [one_mul]
  exact (he _ hz).trans (le_mul_of_one_le_left (abs_nonneg _) (price_ge _))

lemma peak_value (p : Lower d U c C h) (hm : Mode d h (U h) a φ)
    (hf : φ x ≠ 0) (hi : closedBall x h ⊆ d.Ω)
    (hg : Growth d h φ M x) (hM : 0 < M) :
    ∃ z : E N, ‖z‖ ≤ 1 ∧ x + h • z ∈ d.Ω ∧ |φ x| ≤ |φ (x+h • z)| ∧
      Z d U h (x+h • z) ≤ a + M * cost N 1 * (2*N) := by
  let F := fun z => (φ x)⁻¹ * Zoom.zoom x h φ z
  have hF : F 0 = 1 := by simp [F,Zoom.zoom,hf]
  have H (z : E N) (hz : ‖z‖ ≤ 1) : x + h • z ∈ d.Ω := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg p.pos.le]
    exact mul_le_of_le_one_right p.pos.le hz
  obtain ⟨z,hz,he,hl⟩ := Zoom.raise_point (mul_pos hM (cost_pos N 1))
    (show 0 < F 0 from hF.symm ▸ one_pos) (by
      intro z hz
      have hk := subset_closure (H _ hz)
      refine ⟨contDiffAt_const.mul ((hm.1.1 _ hk).comp (f := fun z => x+h • z) z
        (by fun_prop)),?_⟩
      dsimp only [F,Zoom.zoom]
      rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hf),mul_comm |φ x|]
      exact (hg _ hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (price_le hz) hM.le) (abs_nonneg _)))
  rw [hF] at he
  have hk := subset_closure (H z hz)
  have hq : ContDiffAt ℝ 2 (Zoom.zoom x h φ) z :=
    (hm.1.1 _ hk).comp (f := fun z => x+h • z) z (by fun_prop)
  refine ⟨z,hz,H _ hz,?_,?_⟩
  · have ht := he.trans (le_abs_self _)
    dsimp only [F,Zoom.zoom] at ht
    rwa [abs_mul,abs_inv,le_inv_mul_iff₀ (abs_pos.mpr hf),mul_one] at ht
  have ht : Lap F z = (Z d U h (x+h • z)-a) * F z := by
    rw [show Lap F z = _ from Zoom.lap_mul _ hq,Zoom.lap_zoom φ x z h (hm.1.1 _ hk),
      lap_eq p hm hk]
    unfold F Zoom.zoom
    ring
  rw [ht] at hl
  by_contra! hn
  have hl' : 0 < Z d U h (x+h • z)-a := by
    linarith [show 0 ≤ M*cost N 1*(2*N) from
      mul_nonneg (mul_pos hM (cost_pos N 1)).le (by positivity)]
  linarith [le_mul_of_one_le_right hl'.le he]

end Corner.Concentration
