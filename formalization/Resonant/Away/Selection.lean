module
public import Resonant.Away.Count
public import Resonant.Away.Open

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}
variable {M : ℕ} {θ : ℝ} {P' : Set (E N) → Family N}


def off (d : Data N) (P' : Set (E N) → Family N) (L' : ℝ) :=
  {h : ℝ | Nonresonant d P' L' h}

lemma off_interior (hd : Geometry d) (hv : Calibrated V₀)
    (hr : References V₀ d P') (hL : 0 < L') :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ off d P' L' → h ∈ interior (off d P' L') := by
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  have ha := eventually_all.mpr fun D : Labels d =>
    gap_near ⟨d,hd⟩ (hr D D.2).1 L'
  filter_upwards [ha,all_gaps hd hv hr hL] with h hh hg ho
  rw [mem_interior_iff_mem_nhds]
  have he := eventually_all.mpr fun D : Labels d => hh D (hg ho D D.2)
  filter_upwards [he] with t ht D hD _
  exact ht ⟨D,hD⟩

lemma off_mono (hh : 0 < h) (hs : h ≤ 1) {a b : ℝ} (hab : a ≤ b) (he : h ∈ off d P' a) :
    h ∈ off d P' b := fun D hD hn l hl =>
  (Real.rpow_le_rpow_of_exponent_ge hh hs hab).trans_lt (he D hD hn l hl)

/-- The order n controls both the derivatives and the decay rate. -/
def Eligible (d : Data N) (D : Set (E N)) (U : Family N) (n : ℕ) (h : ℝ) (u : Field N) :=
  Exact d h u ∧ ProfileSign d D u ∧ Smooth d.closed (U h) ∧
  ∀ j ≤ n, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u - U h) x‖ ≤ h^n

lemma eligible_gap (hd : Geometry d) (hv : Calibrated V₀) (hD : Label d D')
    (hr : Reference V₀ d D' U) (hL : 0 < L') (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Gap d h (U h) (h^L') → ∃ u, Eligible d D' U n h u := by
  obtain ⟨Y,hy,he,_⟩ := gap_branch hd hv hD hr hL
  have hj (j : ℕ) (_ : j ∈ Iic n) : ∀ᶠ h in 𝓝[>] (0:ℝ), Gap d h (U h) (h^L') →
      ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (Y h - U h) x‖ ≤ h^n := by
    obtain ⟨K,hK,hb⟩ := hy.2 j ((n:ℝ)+1) (by positivity)
    filter_upwards [hb,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (inv_pos.mpr hK))] with h hh hp hl hg x hx
    change 0 < h at hp
    refine (hh hg x hx).trans ?_
    rw [Real.rpow_add_one hp.ne',Real.rpow_natCast,mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hl hK.le).trans_eq (inv_mul_cancel₀ hK.ne'))
  filter_upwards [he,hy.1,(eventually_all_finite (finite_Iic n)).mpr hj] with h hh hs hj hg
  exact ⟨Y h,(hh hg).1,(hh hg).2,(hs hg).2,fun j hj' => hj j hj' hg⟩


def order (N n : ℕ) : ℝ := N + (n:ℝ) + 1

lemma order_pos (N n : ℕ) : 0 < order N n := by unfold order; positivity

lemma order_mono {i j : ℕ} (hij : i ≤ j) : order N i ≤ order N j := by
  unfold order
  gcongr

def stage (d : Data N) (P' : Set (E N) → Family N) (n : ℕ) :=
  interior {h : ℝ | h ∈ Ioo (0:ℝ) 1 ∧ n*h < 1 ∧ h ∈ off d P' (order N n) ∧
    ∀ D, Label d D → ∃ u, Eligible d D (P' D) n h u}

lemma in_stage (hd : Geometry d) (hv : Calibrated V₀) (hr : References V₀ d P') (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ off d P' (order N n) → h ∈ stage d P' n := by
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  have ha := eventually_all.mpr fun D : Labels d =>
    eligible_gap hd hv D.2 (hr D D.2) (order_pos N n) n
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), (n:ℝ)*h < 1 :=
    ((continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simp))
  have he := (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
    ((ha.and hb).and ((all_gaps hd hv hr (order_pos N n)).and
      (show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 1 from Ioo_mem_nhdsGT one_pos)))
  filter_upwards [he,off_interior hd hv hr (order_pos N n)] with h hh ho hg
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hh,mem_interior_iff_mem_nhds.mp (ho hg)] with t ht he
  exact ⟨ht.2.2,ht.1.2,he,fun D hD => ht.1.1 ⟨D,hD⟩ (ht.2.1 he D hD)⟩

def common (d : Data N) (P' : Set (E N) → Family N) := ⋃ n, stage d P' n

lemma stage_info {n : ℕ} (hi : h ∈ stage d P' n) :
    h ∈ Ioo (0:ℝ) 1 ∧ n*h < 1 ∧ h ∈ off d P' (order N n) ∧
    ∀ D, Label d D → ∃ u, Eligible d D (P' D) n h u := interior_subset hi

lemma common_pos : common d P' ⊆ Ioi 0 := by
  intro h hh
  obtain ⟨n,hn⟩ := mem_iUnion.mp hh
  exact (stage_info hn).1.1

lemma last_stage (hh : h ∈ common d P') :
    ∃ n, h ∈ stage d P' n ∧ ∀ j, h ∈ stage d P' j → j ≤ n := by
  have hp : 0 < h := common_pos hh
  obtain ⟨m,hm⟩ := exists_nat_gt (1/h)
  have ht : {n | h ∈ stage d P' n}.Finite := by
    refine (finite_Iio m).subset fun n hn => ?_
    have h' := (lt_div_iff₀ hp).mpr (stage_info hn).2.1
    exact_mod_cast h'.trans hm
  obtain ⟨n,hn,he⟩ := ht.exists_maximal (mem_iUnion.mp hh)
  exact ⟨n,hn,fun j hj => le_of_not_gt fun hg => hg.not_ge (he hj hg.le)⟩


lemma stages_grow (hd : Geometry d) (hv : Calibrated V₀) (hr : References V₀ d P')
    {m : ℝ → ℕ} (hm : ∀ h ∈ common d P', h ∈ stage d P' (m h) ∧
      ∀ j, h ∈ stage d P' j → j ≤ m h) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ common d P' → n ≤ m h := by
  filter_upwards [in_stage hd hv hr n] with h hi hh
  obtain ⟨hs,hmax⟩ := hm h hh
  obtain ⟨⟨hp,h1⟩,_,ho,_⟩ := stage_info hs
  by_contra! hlt
  exact hlt.not_ge (hmax _ (hi (off_mono hp h1.le (order_mono hlt.le) ho)))

lemma common_solution (hd : Geometry d) (hv : Calibrated V₀) (hr : References V₀ d P')
    (hD : Label d D') : ∃ Y : Family N, FlatOn d (common d P') Y (P' D') ∧
      ∀ h ∈ common d P', Solves d h (Y h) ∧ ProfileSign d D' (Y h) ∧ Corner.Regular d h (Y h) := by
  choose! m hm using fun h (hh : h ∈ common d P') => last_stage hh
  choose! Y hY using fun h (hh : h ∈ common d P') => (stage_info (hm h hh).1).2.2.2 D' hD
  refine ⟨Y,⟨Eventually.of_forall fun h hh => ⟨(hY h hh).1.1,(hY h hh).2.2.1⟩,?_⟩,
    fun h hh => ⟨(hY h hh).1.2.1,(hY h hh).2.1,(hY h hh).1.2.2.1⟩⟩
  intro j K _
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine ⟨1,one_pos,?_⟩
  filter_upwards [stages_grow hd hv hr hm (max j k)] with h hg hh x hx
  obtain ⟨hj,hk'⟩ := max_le_iff.mp (hg hh)
  obtain ⟨hp,h1⟩ := (stage_info (hm h hh).1).1
  refine ((hY h hh).2.2.2 j hj x hx).trans ?_
  rw [one_mul,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hp h1.le (hk.le.trans (Nat.cast_le.mpr hk'))

lemma good_of_flat (hd : Geometry d) (hv : Calibrated V₀) (hr : References V₀ d P')
    (hf : Flat (outsideLength (common d P'))) : GoodSet d P' :=
  ⟨common d P',isOpen_iUnion fun _ => isOpen_interior,common_pos,hf,
    fun _ hD => common_solution hd hv hr hD⟩

end Corner.Away
