module
public import Resonant.NormalODE.Intrinsic
public import Resonant.NormalODE.Series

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
    {A : Series (E N × X)} {r : ℕ}


/-- A one-sided smooth cutoff that is already exact in a neighbourhood
of the closed ray from 1. -/
def short (σ : ℝ) (m : ℤ) (a : Series X) (r : ℕ) (x : X) (s : ℝ) :=
  ∑ k ∈ Finset.range r, a σ k x * (step (m-k) (3*(σ*s)) / (3:ℝ)^(m-(k:ℤ)))

def raw (σ : ℝ) (m : ℤ) (a : Series X) (r : ℕ) (x : X) (s : ℝ) :=
  ∑ k ∈ Finset.range r, a σ k x * |s|^(m-(k:ℤ))

section
variable {U : Set X} {c : Series X} {H : X → Line}

lemma short_reg (hc : Regular U c) (hσ : Side σ) (m : ℤ) (r : ℕ) :
    Reg U (short σ m c r) := by
  intro x hx t
  unfold Function.uncurry short
  apply ContDiffAt.sum
  intro k _
  exact ((hc σ hσ k x hx).comp (f := Prod.fst) (x,t) contDiffAt_fst).mul
    (((step_inf _).contDiffAt.comp (f := fun z : X × ℝ => 3*(σ*z.2)) (x,t)
      (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_snd))).div_const _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma short_eq (hσ : Side σ) (c : Series X) (m : ℤ) (r : ℕ) (x : X)
    (hs : 2 ≤ 3*(σ*s)) : short σ m c r x s = raw σ m c r x s := by
  have he : |s| = σ*s := by
    rw [← hσ.arg (show 0 ≤ σ*s by linarith),hσ.twice]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [step_high _ hs,mul_zpow,he,mul_div_cancel_left₀ _ (by positivity)]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma poly_eq (hσ : Side σ) (c : Series X) (m : ℤ) (r : ℕ) (x : X)
    (hs : 2 ≤ σ*s) : poly m c r x s = raw σ m c r x s := by
  have he : |s| = σ*s := by
    rw [← hσ.arg (show 0 ≤ σ*s by linarith),hσ.twice]
  rw [poly_side hσ]
  simp only [part,Pi.add_apply,Finset.sum_apply,mono,Pi.mul_apply,coeff,cap,
    step_high _ hs,step_low _ (show -σ*s ≤ 1 by linarith),mul_zero,Finset.sum_const_zero,
    add_zero,raw,he]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma agree_short (hσ : Side σ) (U : Set X) (H : X → Line) (c : Series X) (m : ℤ) (r : ℕ) :
    Agree U σ (H - poly m c r) (H - short σ m c r) := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht x _
  have hs : 2 ≤ σ*(σ*t) := (hσ.twice _).symm ▸ ht
  simp only [Pi.sub_apply,poly_eq hσ _ _ _ _ hs,short_eq hσ _ _ _ _ (show 2 ≤ 3*(σ*(σ*t)) by
    linarith)]

end

lemma mixed_short (hσ : Side σ) (hs : 1 ≤ σ*s) (F : E N × X → Line)
    (A : Series (E N × X)) (m : ℤ) (r i j : ℕ) (z : E N × X) (w : Fin l → X) :
    ParamMixed d (F - short σ m A r) i j l z s w = ParamMixed d (F - raw σ m A r) i j l z s w := by
  unfold ParamMixed Mixed
  congr 2
  funext x
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [((continuous_const.mul (continuous_const.mul continuous_id)).continuousAt
    (x := s)).eventually (lt_mem_nhds (show (2:ℝ) < 3*(σ*s) by linarith))] with t ht
  change 2 < 3*(σ*t) at ht
  simp only [Pi.sub_apply,short_eq hσ _ _ _ _ ht.le]


def footSeries (π : E N → E N) (A : Series (E N × X)) : Series (E N × X) :=
  fun σ k => A σ k ∘ foot π

lemma Retract.expansion (h : Retract d π O P) (hf : ParamTails d O F m A) :
    ExpansionAt P m (footSeries π A) (F ∘ foot π) := by
  have ha : Regular (overSurface d O) A := fun σ hσ => (hf.2 σ hσ).1
  have hr : Regular P (footSeries π A) := fun σ hσ k z hz =>
    (ha σ hσ k _ (h.lands hz)).comp _ (h.base hz)
  have hg : Reg (overSurface d O) F := hf.1
  refine ⟨hr,fun r σ hσ => ?_⟩
  have he : Symbol P σ (m-r) (F ∘ foot π - short σ m (footSeries π A) r) := by
    intro j
    have hh : Intr d O σ (m-r-j) (F - short σ m A r) j := by
      intro K hk hc i l
      obtain ⟨C,hC,hb⟩ := (hf.2 σ hσ).2 K hk hc r i j l
      refine ⟨C,hC,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht z hz w hw
      have ht' : 1 ≤ σ*(σ*t) := by rw [Side.twice hσ]; exact ht
      rw [mixed_short hσ ht']
      simpa only [Side.arg hσ (zero_le_one.trans ht)] using! hb z hz _ ht' w hw
    exact hh.order h (hg.sub (short_reg ha hσ _ _))
  exact he.agree h.op hσ ((h.reg hg).sub (hr.poly_symbol h.op _ _).reg)
    ((agree_short hσ P _ _ _ _).mono fun t ht z hz => (ht z hz).symm)

lemma Retract.schwartz (h : Retract d π O P) (hf : LocalSchwartz d O F) :
    Schwartz P (F ∘ foot π) := by
  intro n σ hσ j
  have he : Intr d O σ (n-j) F j := by
    intro K hk hc i l
    let k := (-(n-j)).toNat
    obtain ⟨C,hC,hb⟩ := hf.2 K hk hc i j k l
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht z hz w hw
    have hp : 0 < t := by linarith
    have hb' := hb z hz (σ*t) w hw
    rw [Side.arg hσ hp.le] at hb'
    calc
      _ ≤ C / (1+t)^k := (le_div_iff₀' (by positivity)).mpr hb'
      _ ≤ C / t^k := div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ hp.le (by linarith) _)
      _ = C * t^(-(k:ℤ)) := by rw [zpow_neg,zpow_natCast,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ht (by dsimp [k]; omega)) hC.le
  exact he.order h hf.1

end Corner.NormalODE
