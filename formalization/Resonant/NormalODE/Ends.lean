module
public import Resonant.NormalODE.Dilation

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}

variable {p q : X → ℝ}



def Side (σ : ℝ) := σ = -1 ∨ σ = 1

lemma Side.sq (hσ : Side σ) : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
lemma Side.twice (hσ : Side σ) (t : ℝ) : σ*(σ*t) = t := by rw [← mul_assoc,hσ.sq,one_mul]
lemma Side.abs (hσ : Side σ) : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
lemma Side.arg (hσ : Side σ) (ht : 0 ≤ t) : |σ*t| = t := by
  rw [abs_mul,hσ.abs,one_mul,abs_of_nonneg ht]

def Agree (O : Set X) (σ : ℝ) (F G : X → Line) :=
  ∀ᶠ t in atTop, ∀ x ∈ O, F x (σ*t) = G x (σ*t)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Agree.line (h : Agree O σ F G) (hσ : Side σ) (j : ℕ) :
    Agree O σ (rd F j) (rd G j) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop R] with t ht x hx
  have he : F x =ᶠ[𝓝 (σ*t)] G x := by
    have hh : R < σ*(σ*t) := (hσ.twice t).symm ▸ ht
    filter_upwards [(continuous_const.mul (continuous_id' (X := ℝ))).continuousAt.eventually
      (Ioi_mem_nhds hh)] with s hs
    simpa only [hσ.twice] using hR (σ*s) (le_of_lt hs) x hx
  exact he.iteratedDeriv_eq j

omit [NormedSpace ℝ X] in
lemma Size.agree (h : Size O σ m F) (he : Agree O σ F G) : Size O σ m G := by
  intro K hk hc
  obtain ⟨C,hC,H⟩ := h K hk hc
  exact ⟨C,hC,(H.and he).mono fun _ h x hx => (h.2 x (hk hx)) ▸ h.1 x hx⟩

lemma Rates.agree (h : Rates O σ m F i) (ho : IsOpen O) (he : Agree O σ F G) :
    Rates O σ m G i := by
  induction i generalizing F G with
  | zero => exact h.size.agree he
  | succ i ih =>
    refine ⟨h.size.agree he,fun e => ih (h.2 e) ?_⟩
    filter_upwards [he] with t ht x hx
    have hh : (fun y => F y (σ*t)) =ᶠ[𝓝 x] fun y => G y (σ*t) :=
      (ho.eventually_mem hx).mono (fun y hy => ht y hy)
    exact DFunLike.congr_fun hh.fderiv_eq _

lemma Symbol.agree (h : Symbol O σ m F) (ho : IsOpen O) (hσ : Side σ)
    (hg : Reg O G) (he : Agree O σ F G) : Symbol O σ m G :=
  fun j => ⟨hg.line j,fun i => ((h j).rates i).agree ho (he.line hσ j)⟩

lemma Order.ray (h : Order O σ m F) (hk : K ⊆ O) (hc : IsCompact K) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ K, |F x (σ*t)| ≤ C*t^m := by
  obtain ⟨C,hC,h1⟩ := h.size K hk hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp h1
  let G := fun p : X × ℝ => F p.1 (σ*p.2) / p.2^m
  have hg : ContinuousOn G (K ×ˢ Icc 1 R) := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    have hf := (h.reg x (hk hx) (σ*s)).continuousAt.comp
      (f := fun z : X × ℝ => (z.1,σ*z.2)) (x := (x,s)) (by fun_prop)
    exact (hf.div (continuousAt_snd.zpow₀ m (Or.inl ((zero_lt_one.trans_le hs.1).ne')))
      (zpow_ne_zero _ ((zero_lt_one.trans_le hs.1).ne'))).continuousWithinAt
  obtain ⟨D,hD⟩ := (hc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine ⟨max C D,lt_max_of_lt_left hC,fun t ht x hx => ?_⟩
  rcases le_total R t with ht'|ht'
  · exact (hR _ ht' _ hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hp := zpow_pos (zero_lt_one.trans_le ht) m
  have hh : ‖F x (σ*t)/t^m‖ ≤ max C D :=
    (hD (x,t) ⟨hx,ht,ht'⟩).trans (le_max_right _ _)
  rwa [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hh


end Corner.NormalODE

