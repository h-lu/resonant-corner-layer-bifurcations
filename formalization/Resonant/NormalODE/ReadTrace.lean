module
public import Resonant.NormalODE.Slots
public import Resonant.NormalODE.TraceTail
public import Resonant.NormalODE.Growth

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}


structure Region (d : Data N) (O : Set (E N × X)) : Prop where
  op : IsOpen O
  normal : ∀ z ∈ O, ContDiffAt ℝ ∞ d.normal z.1

def UniformMixed (d : Data N) (K : Set (E N × X)) (F : E N × X → Line)
    (i j l : ℕ) (S : Set ℝ) (u : Line) :=
  ∃ C > 0, ∀ z ∈ K, ∀ s ∈ S, ∀ w : Fin l → X, (∀ a, ‖w a‖ ≤ 1) →
    ParamMixed d F i j l z s w ≤ C * u s

omit [NormedSpace ℝ X] in
lemma unit_tuple (w : Fin l → X) (hw : ∀ a, ‖w a‖ ≤ 1) :
    w ∈ closedBall (0 : Fin l → X) 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact hw

lemma Region.mixed (ho : Region d O) (hf : Reg O F) (hk : K ⊆ O) {S : Set ℝ} {u : Line}
    (hu : ∀ s ∈ S, 0 ≤ u s) (h : ∀ I : Fin i → Fin N, ∃ C > 0,
      ∀ z ∈ K ×ˢ closedBall (0 : Fin l → X) 1, ∀ s ∈ S, |box d (axes I) F j l z s| ≤ C * u s) :
    UniformMixed d K F i j l S u := by
  choose C _ hC using h
  let r := ∑ I, (C I)^2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt r + 1,by positivity,fun z hz s hs w hw => ?_⟩
  rw [block_norm i j w (ho.normal z (hk hz)) (hf z (hk hz) s)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hu _ hs))
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (hu _ hs),?_⟩
  rw [mul_pow,Real.sq_sqrt hr]
  unfold r
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_pow]
  exact sq_le_sq.mpr ((hC I (z,w) ⟨hz,unit_tuple w hw⟩ s hs).trans (le_abs_self _))

variable [FiniteDimensional ℝ X]

lemma Region.mixed_ray (ho : Region d O) (hf : Reg O F) (hk : K ⊆ O) (hc : IsCompact K)
    (hσ : Side σ) (h : Order O σ m (rd F j)) (i l : ℕ) :
    UniformMixed d K F i j l {s | 1 ≤ σ*s} (fun s => |s|^m) := by
  apply ho.mixed hf hk (fun _ _ => by positivity)
  intro I
  obtain ⟨C,hC,hb⟩ := (h.box_bound ho.op hf ho.normal (axes I) l).ray
    (prod_mono hk (subset_univ _)) (hc.prod (isCompact_closedBall 0 1))
  refine ⟨C,hC,fun z hz s hs => ?_⟩
  change 1 ≤ σ*s at hs
  have he : |s| = σ*s := by
    rw [← hσ.arg (show 0 ≤ σ*s by linarith),hσ.twice]
  simpa only [hσ.twice,he] using hb _ hs z hz

lemma Region.mixed_weight (ho : Region d O) (hf : Reg O F) (hk : K ⊆ O) (hc : IsCompact K)
    (h : Bound O m (rd F j)) (i l : ℕ) :
    UniformMixed d K F i j l univ (fun s => (1+|s|)^m) := by
  apply ho.mixed hf hk (fun _ _ => by positivity)
  intro I
  have hh : Bound (O ×ˢ univ) m (box d (axes I) F j l) :=
    fun σ hσ => (h σ hσ).box_bound ho.op hf ho.normal _ _
  obtain ⟨C,hC,hb⟩ := hh.weight (prod_mono hk (subset_univ _))
    (hc.prod (isCompact_closedBall 0 1))
  exact ⟨C,hC,fun z hz s _ => hb z hz s⟩


lemma Region.param_tails (ho : Region d O) {A : Series (E N × X)}
    (hf : ExpansionAt O m A F) : ParamTails d O F m A := by
  refine ⟨fun z hz => hf.symbol.reg z hz.1,fun σ hσ =>
    ⟨fun k z hz => hf.1 σ hσ k z hz.1,?_⟩⟩
  intro K hk hc r i j l
  have hh := (hf.2 r σ hσ).agree ho.op hσ
    (hf.symbol.reg.sub (short_reg hf.1 hσ m r)) (agree_short hσ _ _ _ _ _)
  obtain ⟨C,hC,hb⟩ := ho.mixed_ray hh.reg (show K ⊆ O from fun _ hz => (hk hz).1)
    hc hσ (hh j) i l
  refine ⟨C,hC,fun z hz s hs w hw => ?_⟩
  have he := hb z hz s hs w hw
  rw [mixed_short hσ hs] at he
  exact he

lemma Region.local_schwartz (ho : Region d O) (hf : Schwartz O F) :
    LocalSchwartz d O F := by
  refine ⟨fun z hz => (hf 0).reg z hz.1,?_⟩
  intro K hk hc i j k l
  have hh : Bound O (-(k:ℤ)) (rd F j) := by
    simpa using ((hf (-(k:ℤ)+j)).line j).bound
  obtain ⟨C,hC,hb⟩ := ho.mixed_weight (hf 0).reg
    (show K ⊆ O from fun _ hz => (hk hz).1) hc hh i l
  refine ⟨C,hC,fun z hz s w hw => ?_⟩
  have he := hb z hz s (mem_univ s) w hw
  simp only [zpow_neg,zpow_natCast,← div_eq_mul_inv] at he
  exact (le_div_iff₀' (by positivity)).mp he

end Corner.NormalODE
