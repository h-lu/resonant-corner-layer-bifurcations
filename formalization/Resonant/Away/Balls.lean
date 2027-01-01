module
public import Resonant.Physical.Tangency

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}


/-- An interior testing ball at distance at most a constant times
its radius. Only centres in the open domain are tested. -/
def Balls (d : Data N) (K : Set (E N)) :=
  ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ K, x ∈ d.Ω →
    ∃ y, ball y r ⊆ d.Ω ∧ dist x y ≤ C*r

lemma boundary_balls {v : E N} (h : Outward d.Ω x v) :
    ∃ K ∈ 𝓝 x, Balls d K := by
  obtain ⟨f,hf,_,hn,hs,_⟩ := h
  let L := fderiv ℝ f x
  have hp : 0 < L (gradient f x) := Physical.grad_dir_pos hn
  let u := (-(‖L‖+2) / L (gradient f x)) • gradient f x
  have hu : L u = -(‖L‖+2) := by
    rw [show u = _ • _ from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne']
  let C := 1 + ‖u‖
  have hC : 0 < C := by unfold C; positivity
  have ht : HasStrictFDerivAt f L x :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  have he := ht.isLittleO.def (inv_pos.mpr hC)
  obtain ⟨a,ha,hb⟩ := eventually_nhds_iff_ball.mp
    ((he.and (continuousAt_fst.eventually hs)).and (continuousAt_snd.eventually hs))
  refine ⟨ball x (a/2),ball_mem_nhds _ (by positivity),C,hC,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < a/2/C by positivity))] with r hr hr' z hz hz'
  change 0 < r at hr
  refine ⟨z+r • u,?_,?_⟩
  · intro y hy
    have hd : ‖y - (z+r • u)‖ ≤ r := (dist_eq_norm ..).symm.le.trans (mem_ball.mp hy).le
    have hdist : ‖y-z‖ ≤ C*r := by
      have hk := norm_sub_le (y - (z+r • u)) (-(r • u))
      rw [show y-(z+r • u) - -(r • u) = y-z by abel,norm_neg,norm_smul,
        Real.norm_of_nonneg hr.le] at hk
      unfold C
      linarith
    have hy' : dist y x < a := by
      have hl := (lt_div_iff₀ hC).mp (show r < a/2/C from hr')
      rw [← dist_eq_norm] at hdist
      linarith [mem_ball.mp hz,dist_triangle y z x]
    have hpair : (y,z) ∈ ball (x,x) a := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hy',by dsimp; linarith [mem_ball.mp hz]⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := hb _ hpair
    change ‖f y - f z - L (y-z)‖ ≤ C⁻¹ * ‖y-z‖ at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_left hdist (inv_pos.mpr hC).le)
    rw [inv_mul_cancel_left₀ hC.ne',Real.norm_eq_abs] at h4
    have h5 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((L.le_opNorm (y - (z+r • u))).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))
    rw [map_sub,map_add,map_smul,smul_eq_mul,hu] at h5
    apply h2.mpr
    rw [map_sub] at h4
    have hf' : f z < 0 := h3.mp hz'
    change f y < 0
    linarith [le_abs_self (f y - f z - (L y - L z))]
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
  unfold C
  linarith


lemma testing_balls (hd : Geometry d) : Balls d d.closed := by
  refine hd.compact.induction_on (p := Balls d) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hs ⟨C,hC,hb⟩
    exact ⟨C,hC,hb.mono fun _ hr _ hx => hr _ (hs hx)⟩
  · rintro S T ⟨C,hC,hb⟩ ⟨D,hD,hb'⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hb,hb',eventually_mem_nhdsWithin] with r hr hr' hp x hx hx'
    have hp' : 0 ≤ r := le_of_lt (show 0 < r from hp)
    rcases hx with hx|hx
    · exact (hr x hx hx').imp fun _ h =>
        ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp')⟩
    exact (hr' x hx hx').imp fun _ h =>
      ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp')⟩
  intro x hx
  by_cases he : x ∈ d.Ω
  · obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (hd.isOpen.mem_nhds he)
    refine ⟨ball x (a/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      1,one_pos,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ha))] with r hr h y hy _
    change r < a/2 at h
    refine ⟨y,fun z hz => hb (mem_ball.mpr ?_),by simpa using (show 0 < r from hr).le⟩
    linarith [mem_ball.mp hz,mem_ball.mp hy,dist_triangle z y x]
  obtain ⟨v,hv⟩ := hd.domain.2.2.2 x (by rw [hd.isOpen.frontier_eq]; exact ⟨hx,he⟩)
  obtain ⟨K,hK,hb⟩ := boundary_balls (d := d) hv
  exact ⟨K,mem_nhdsWithin_of_mem_nhds hK,hb⟩

end Corner.Away
