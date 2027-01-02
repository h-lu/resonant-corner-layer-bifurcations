module
public import Resonant.Separation.Tube

@[expose] public noncomputable section
namespace Corner.Round
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {N : ℕ} {o x y z : E N} {r t : ℝ} {Ω : Set (E N)}

def auxiliary (Ω : Set (E N)) (o : E N) (r : ℝ) : Data N :=
  ⟨Ω,0,fun x => ‖x-o‖^2 - r^2,r/4⟩

lemma aux_grad (Ω : Set (E N)) (o x : E N) (r : ℝ) :
    gradient (auxiliary Ω o r).q x = (2:ℝ) • (x-o) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left]
  have h := (((hasFDerivAt_id x).sub_const o).norm_sq).sub_const (r^2)
  rw [show (auxiliary Ω o r).q = (fun y => ‖id y-o‖^2-r^2) from rfl,h.fderiv]
  simp [two_smul,two_mul,inner_sub_left]

lemma background (ho : Domain Ω) (hN : 2 ≤ N) (hr : 0 < r) (hb : ball o (2*r) ⊆ Ω) :
    Geometry (auxiliary Ω o r) := by
  let d := auxiliary Ω o r
  have hi : Metric.sphere o r ⊆ Ω := (sphere_subset_ball (by linarith : r < 2*r)).trans hb
  have hs : d.surface = Metric.sphere o r := by
    ext x
    rw [mem_sphere,dist_eq_norm]
    constructor
    · intro hx
      have h : ‖x-o‖^2-r^2 = 0 := hx.2
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h)).resolve_right
        (by linarith [norm_nonneg (x-o)])
    · intro hx
      refine ⟨subset_closure (hi (mem_sphere.mpr (by rw [dist_eq_norm,hx]))),?_⟩
      change ‖x-o‖^2-r^2 = 0
      rw [hx,sub_self]
  have hk : ∀ z ∈ d.surface, d.κ z = 2*r := by
    intro z hz
    rw [hs,mem_sphere,dist_eq_norm] at hz
    rw [Data.κ,aux_grad,norm_smul,hz,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hN,ho,fun _ _ => contDiffAt_const,fun _ _ =>
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const,hs.symm ▸ nonempty hN o hr,
    hs.symm ▸ isCompact_sphere o r,hs.symm ▸ hi,fun z hz => (hk z hz).symm ▸ by positivity,?_⟩
  apply tube (a := r/2) hN hs _ (by change 0 < r/4; positivity)
    (by change r/4 < r/2; linarith) (by linarith)
  · intro x hx
    refine ⟨hb (mem_ball.mpr (by rw [dist_eq_norm]; linarith [(abs_lt.mp hx).2])),?_⟩
    change r < ‖x-o‖ ↔ 0 < ‖x-o‖^2-r^2
    rw [sub_pos,sq_lt_sq₀ hr.le (norm_nonneg _)]
  · intro z hz
    rw [Data.normal,hk _ hz,aux_grad,smul_smul,show (2*r)⁻¹ * 2 = r⁻¹ by field_simp]

lemma exists_geometry (ho : Domain Ω) (hN : 2 ≤ N) : ∃ d : Data N, d.Ω = Ω ∧ Geometry d := by
  obtain ⟨o,h⟩ := ho.2.2.1.nonempty
  obtain ⟨r,hr,hb⟩ := isOpen_iff.mp ho.1 o h
  exact ⟨_,rfl,background ho hN (half_pos hr) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hb)⟩
end Corner.Round
