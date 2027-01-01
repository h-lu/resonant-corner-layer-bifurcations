module
public import Resonant.WindowGap.Region

@[expose] public noncomputable section
namespace Corner.WindowGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch

lemma reach (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hp : 10 ≤ p) (hc : 0 < c) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m, Center Y L H n m →
    ∀ h ∈ region H p, NearEnergy v Y L c h n m ∧ energy v Y n m h < 1 := by
  let F := fun z : ℝ × ℝ => (Real.exp z.1)^2 * (z.2 + v.a) - v.a
  have he : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), |F z| < min 1 (c/2) :=
    (show Continuous F by unfold F; fun_prop).abs.continuousAt
      (gt_mem_nhds (by simpa [F] using lt_min zero_lt_one (half_pos hc)))
  obtain ⟨D,hD,W,hW,hall⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,h'⟩ := Metric.mem_nhds_iff.mp hW
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, |h*avg (betaZero v Y)| < c/2 :=
    (Azimuth.small.mul_const _).abs.eventually (gt_mem_nhds (by simpa using half_pos hc))
  filter_upwards [time_small hp (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ D from hD),across hp ha,
    Quartic.mean_energy hv.a_pos hm hw hδ] with H ht ha he n m h₀ h hh
  have hy := h' (show energy v Y n m H ∈ ball 0 δ from by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact he n m h₀.1 h₀.2.1 h₀.2.2)
  have hb : |energy v Y n m h| < min 1 (c/2) := by
    obtain ⟨t,ht',rfl⟩ := hh
    rw [show energy v Y n m (timeH H t) = F (t,energy v Y n m H) by unfold F timeH energy; ring]
    exact hall (show (t,energy v Y n m H) ∈ D ×ˢ W from ⟨ht t ht',hy⟩)
  refine ⟨⟨h₀.1,.inl ?_⟩,(le_abs_self _).trans_lt (lt_min_iff.mp hb).1⟩
  rw [comparison]
  exact (abs_add_le ..).trans (by linarith [(lt_min_iff.mp hb).2,ha h hh])

lemma speed (hv : Calibrated v) (hC : 0 < C) (hh : 0 < H) (hl : H/2 < h) (hu : h < 1)
    (he : energy v Y n m h < 1) (hs : WaveSpeed Y L h C n m σ) :
    |deriv (fun a => L a n m σ) h| ≤ (4*(1+v.a)+2*C)/H := by
  have hp : 0 < h := (half_pos hh).trans hl
  obtain ⟨hf,hd⟩ := hs
  rw [RefBuild.log_one hf] at hd
  rw [energy_eq] at he
  have ha : C * (if Y.toroidal then h^2 else h) ≤ C := by
    apply mul_le_of_le_one_right hC.le
    split <;> nlinarith
  have hb := abs_le.mp (hd.trans ha)
  rw [le_div_iff₀ hh]
  refine le_trans (mul_le_mul_of_nonneg_left (show H ≤ 2*h by linarith) (abs_nonneg _)) ?_
  rw [show ∀ a : ℝ, |a| * (2*h) = 2*|h*a| by
    intro a; rw [abs_mul,abs_of_pos hp]; ring]
  have hb' := hv.a_pos
  nlinarith [abs_le.mpr (show -(2*(1+v.a)+C) ≤ h * deriv (fun a => L a n m σ) h ∧
    h * deriv (fun a => L a n m σ) h ≤ 2*(1+v.a)+C by
      constructor <;> nlinarith [sq_nonneg (meridianK Y h n),sq_nonneg (h*m)])]

lemma transport (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hp : 10 ≤ p) :
    ∃ D > (0:ℝ), ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m, Center Y L H n m →
      ∀ h ∈ region H p, ∀ σ, |L h n m σ| ≤ D * H^10 := by
  obtain ⟨c,hc,C,hC,ε,hε,_,hl,_,hd,_⟩ := hw.2.2
  let D := 4*(1+v.a)+2*C
  have hv' := hv.a_pos
  have hD : 0 < D := by unfold D; positivity
  have h₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 ε ∧ x < 1 :=
    (eventually_mem_nhdsWithin.and (Azimuth.small.eventually (gt_mem_nhds hε))).and
      (Azimuth.small.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1+2*D,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,across hp h₀,reach hv hm hw hp hc,ratio hp,
    centered hv hm hw 10] with H hH he hr hs hh n m hn h hx σ
  change 0 < H at hH
  have hi : region H p ⊆ Ioo 0 ε := fun x hx => (he x hx).1
  have hj : MeasurableSet (region H p) := by rw [interval hH]; exact measurableSet_Icc
  have hb : ∀ᵐ x ∂volume.restrict (region H p),
      |deriv (fun a => L a n m σ) x| ≤ D / H := by
    filter_upwards [ae_restrict_mem hj,ae_restrict_of_ae_restrict_of_subset hi hd]
      with x hx h'
    obtain ⟨hn',he'⟩ := hr n m hn x hx
    exact speed hv hC hH (hs _ hx).1 (he x hx).2 he' (h' n m hn' σ)
  have ho : OrdConnected (region H p) := by rw [interval hH]; exact ordConnected_Icc
  have ht := ShapeGraph.direct_bound ho ((hl n m σ).mono hi) hb (inside hH) hx
  have hdis : |h-H| ≤ 2*H^11 := by
    obtain ⟨t,ht₀,rfl⟩ := hx
    exact displacement hp hH (he _ (inside hH)).2 ht₀
  have hm' := ht.trans (mul_le_mul_of_nonneg_left hdis (div_pos hD hH).le)
  have heq : D / H * (2*H^11) = 2*D*H^10 := by field_simp
  rw [heq] at hm'
  have ha := abs_sub_le (L h n m σ) (L H n m σ) 0
  rw [sub_zero,sub_zero] at ha
  linarith only [ha,hm',(hh _ _ hn).2 σ]

end Corner.WindowGap
