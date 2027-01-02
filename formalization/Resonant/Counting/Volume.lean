module
public import Resonant.Counting.Translate

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

def core (d : Data N) (A h : ℝ) := {x ∈ d.closed | |d.q x| ≤ A*h}

lemma compact_core (hd : Geometry d) : IsCompact (core d A h) := by
  have hq : ContinuousOn d.q d.closed :=
    fun x hx => (hd.gap_smooth x hx).continuousAt.continuousWithinAt
  exact hd.compact.of_isClosed_subset
    (hd.compact.isClosed.isClosed_le hq.abs continuousOn_const) fun _ hx => hx.1

def Thin (d : Data N) (A : ℝ) (S : Set (E N)) :=
  ∃ C > 0, ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (core d A h ∩ S) ≤ C*h ∧
    ∀ x ∈ core d A h ∩ S, closedBall x r ⊆ d.Ω

lemma thin_zero (hd : Geometry d) (hA : 0 < A) (hy : y ∈ d.surface) :
    ∃ S ∈ 𝓝[d.closed] y, Thin d A S := by
  have hn : gradient d.q y ≠ 0 := norm_pos_iff.mp (hd.positive _ hy)
  obtain ⟨u,r,hr,hb⟩ := along (hd.gap_smooth _ hy.1) hn hA
  obtain ⟨C,hC,hv⟩ := translate_le hd.compact u
  obtain ⟨s,hs,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hd.isOpen.mem_nhds (hd.surface_subset hy))
  let R := min r (s/2)
  have hp : 0 < R := lt_min hr (half_pos hs)
  refine ⟨closedBall y R,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hp),C,hC,R,hp,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  constructor
  · refine hv h hh _ (fun _ hx => hx.1.1)
      ((compact_core hd).inter_right isClosed_closedBall).measurableSet ?_
    intro x hx t ht' hz
    have hm := closedBall_subset_closedBall (x := y) (min_le_left r (s/2))
    have he := hb x (hm hx.2) t (hh.trans_le ht') (hm hz.2)
    linarith only [he, (abs_le.mp hx.1.2).1,(abs_le.mp hz.1.2).2,
      mul_le_mul_of_nonneg_left ht' hA.le]
  intro x hx z hz
  apply ht
  rw [mem_closedBall]
  have hR : R ≤ s/2 := min_le_right ..
  linarith [dist_triangle z x y,mem_closedBall.mp hz,mem_closedBall.mp hx.2]

lemma thin (hd : Geometry d) (hA : 0 < A) : Thin d A d.closed := by
  refine hd.compact.induction_on (p := Thin d A) ⟨1,one_pos,1,one_pos,?_⟩ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa using (show 0 < h from hh).le
  · rintro S T hs ⟨C,hC,r,hr,hb⟩
    refine ⟨C,hC,r,hr,?_⟩
    filter_upwards [hb] with h hh
    have hm := inter_subset_inter_right (core d A h) hs
    exact ⟨(measureReal_mono hm (ne_top_of_le_ne_top (compact_core hd).measure_lt_top.ne
      (measure_mono inter_subset_left))).trans hh.1,fun _ hx => hh.2 _ (hm hx)⟩
  · rintro S T ⟨C,hC,r,hr,hb⟩ ⟨K,hK,s,hs,hb'⟩
    refine ⟨C+K,by positivity,min r s,lt_min hr hs,?_⟩
    filter_upwards [hb,hb'] with h hh hh'
    rw [inter_union_distrib_left,add_mul]
    refine ⟨(measureReal_union_le ..).trans (add_le_add hh.1 hh'.1),fun x hx => ?_⟩
    rcases hx with hx|hx
    · exact (closedBall_subset_closedBall (min_le_left ..)).trans (hh.2 _ hx)
    exact (closedBall_subset_closedBall (min_le_right ..)).trans (hh'.2 _ hx)
  intro y hy
  by_cases he : d.q y = 0
  · exact thin_zero hd hA ⟨hy,he⟩
  have hp := abs_pos.mpr he
  refine ⟨{x | |d.q y|/2 < |d.q x|},mem_nhdsWithin_of_mem_nhds
    ((hd.gap_smooth _ hy).continuousAt.abs (Ioi_mem_nhds (half_lt_self hp))),
    1,one_pos,1,one_pos,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < |d.q y|/2/A by positivity)] with h hh
  have he : core d A h ∩ {x | |d.q y|/2 < |d.q x|} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hx'⟩
    exact hx'.not_ge (hx.2.trans (by linarith [(lt_div_iff₀ hA).mp hh.2]))
  simpa [he] using hh.1.le

lemma core_estimate (hd : Geometry d) (hA : 0 < A) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (core d A h) ≤ C*h ∧
      ∀ x ∈ core d A h, closedBall x r ⊆ d.Ω := by
  have hs (h : ℝ) : core d A h ⊆ d.closed := fun _ hx => hx.1
  simpa only [Thin,inter_eq_left.mpr (hs _)] using thin hd hA

end Corner.Counting
