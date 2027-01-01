module
public import Resonant.Diameter.Gain
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}

lemma focus (hr : 0 < r) (hx : r < ‖x‖) :
    ∃ M : Mirror n, 0 < M.side x ∧ M.flip x ∈ ball 0 r ∧ 2*r < dist x (M.flip x) := by
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hr (show 2*r - ‖x‖ < r by linarith))
  have hpos := (le_max_left ..).trans_lt hs
  let u := ‖x‖⁻¹ • x
  have hn : ‖u‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp (hr.trans hx).ne')
  let M : Mirror n := ⟨u,hn,(‖x‖ - s)/2,by linarith⟩
  have he : ‖x‖ • M.unit = x := smul_inv_smul₀ (hr.trans hx).ne' x
  have hm : ⟪M.unit,x⟫ = ‖x‖ := calc
    _ = ⟪M.unit,‖x‖ • M.unit⟫ := by rw [he]
    _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,M.norm]; ring
  have ha : 2*M.side x = ‖x‖ + s := by
    rw [Mirror.side,hm]
    change 2*(‖x‖ - (‖x‖ - s)/2) = _
    ring
  have hb : M.flip x = -(s • M.unit) := by
    rw [Mirror.flip,ha,add_smul,he,sub_add_eq_sub_sub,sub_self,zero_sub]
  refine ⟨M,by linarith [norm_nonneg x],?_,?_⟩
  · rw [mem_ball,dist_zero_right,hb,norm_neg,norm_smul,M.norm,Real.norm_eq_abs,abs_of_pos hpos,mul_one]
    exact hs'
  rw [dist_eq_norm,Mirror.flip,sub_sub_cancel,norm_smul,M.norm,Real.norm_eq_abs,ha,
    abs_of_pos (by positivity),mul_one]
  linarith [(le_max_right ..).trans_lt hs]

lemma far_point (hk : IsCompact K) (hv : volume (closedBall (0:E n) r) < volume K) :
    ∃ x ∈ K, r < ‖x‖ ∧ x ∈ (volume.restrict K).support := by
  by_contra! hn
  have h : ∀ᵐ x ∂volume.restrict K, x ∈ (volume.restrict K).support :=
    Measure.support_mem_ae
  apply hv.not_ge
  apply measure_mono_ae
  filter_upwards [(ae_restrict_iff' hk.measurableSet).mp h] with x hx hx'
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun he => hn x hx' he (hx hx')



lemma better (hk : IsCompact K) (hd : Span K (2*r)) (hr : 0 < r)
    (hv : volume (closedBall (0:E n) r) < volume K) :
    ∃ M : Mirror n, volume (K ∩ closedBall 0 r) < volume (M.polar K ∩ closedBall 0 r) := by
  obtain ⟨x,hx,hf,h⟩ := far_point hk hv
  obtain ⟨M,hp,hm,he⟩ := focus hr hf
  have hx' : x ∈ M.moved K := ⟨hp,fun hn => he.not_ge (hd _ hx _ hn)⟩
  let A := (M.moved K ∩ (closedBall 0 r)ᶜ) ∩ M.flip ⁻¹' ball 0 r
  have ho : IsOpen A := ((M.moved_open hk.isClosed).inter isClosed_closedBall.isOpen_compl).inter
    (isOpen_ball.preimage M.flip_cont)
  have ha : x ∈ A := ⟨⟨hx',by simpa [mem_closedBall] using hf⟩,hm⟩
  have hh := (Measure.mem_support_iff_forall _).mp h A (ho.mem_nhds ha)
  rw [Measure.restrict_apply ho.measurableSet] at hh
  exact ⟨M,M.improve hk (ho.measurableSet.inter hk.measurableSet) hh
    (fun _ hy => ⟨hy.2,hy.1.1.2⟩) (fun _ hy => hy.1.1.1)
    (fun _ hy => ball_subset_closedBall hy.1.2)⟩


end Corner.Diameter
