module
public import Resonant.NormalODE.Local

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


lemma exp_le_power (m : ℤ) : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ≤ t^m := by
  have hl := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (-m).toNat
  filter_upwards [hl.eventually (gt_mem_nhds one_pos),eventually_ge_atTop (1:ℝ)] with t ht h1
  have h0 : 0 < t := zero_lt_one.trans_le h1
  rw [← mul_one (t^m),← inv_mul_le_iff₀ (zpow_pos h0 _),← zpow_neg]
  exact (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h1 (Int.self_le_toNat (-m))) (Real.exp_pos _).le).trans
      (by rw [zpow_natCast]; exact le_of_lt ht)

lemma smooth_iter (h : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (ih.of_le (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).deriv'

lemma tail_symbol {g : Line} (O : Set X) (hf : ContDiff ℝ ∞ f) (hσ : Side σ)
    (ht : Tail g) (he : ∀ᶠ t in atTop, f (σ*t) = g (σ*t)) (m : ℤ) :
    Symbol O σ m (fun _ => f) := by
  intro j
  refine free (f := iteratedDeriv j f) (smooth_iter hf j) ?_
  obtain ⟨C,hC,R,_,hb⟩ := ht j 1 one_pos
  have ha : Agree (univ : Set ℝ) σ (fun _ => f) (fun _ => g) :=
    he.mono fun _ h _ _ => h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ),ha.line hσ j,
    exp_le_power (m-j)] with t ht h0 he hp
  have hd := hb (σ*t) (by rwa [hσ.arg h0.le])
  rw [hσ.arg h0.le,neg_one_mul] at hd
  rw [show iteratedDeriv j f (σ*t) = iteratedDeriv j g (σ*t) from he 0 trivial]
  exact hd.trans (mul_le_mul_of_nonneg_left hp hC.le)

lemma base_tail (O : Set X) (hs : ContDiff ℝ ∞ V) (ht : Tail fun t => V t - |t|)
    (hσ : Side σ) (m : ℤ) : Symbol O σ m (fun _ => V - cap σ 1) := by
  apply tail_symbol O (hs.sub (cap_inf σ _)) hσ ht _ m
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t h
  rw [cap,hσ.twice,step_high _ h.le,zpow_one,hσ.arg (by linarith)]

def potential (V : Line) (p : X → ℝ) : X → Line :=
  coeff (fun x => p x ^ 2) * stretch (fun _ => V) p

lemma Positive.potential_reg (hp : Positive O p) (hs : ContDiff ℝ ∞ V) :
    Reg O (potential V p) := by
  have h1 : Reg O (coeff fun x => p x ^ 2) :=
    fun x hx s => ((hp.1 x hx).pow 2).comp (f := Prod.fst) (x,s) contDiffAt_fst
  have h2 : Reg O (fun _ => V) := fun _ _ _ => hs.contDiffAt.comp _ contDiffAt_snd
  exact h1.mul (h2.dilate hp)

lemma Positive.ends [FiniteDimensional ℝ X] (hp : Positive O p) (ho : IsOpen O)
    (hs : ContDiff ℝ ∞ V) (ht : Tail fun t => V t - |t|)
    (he : ∀ x ∈ O, p x ^ 3 = q x) : LinearEnds O q (potential V p) := by
  intro σ hσ m
  have h1 := ((base_tail O hs ht hσ m).dilate ho hp hσ).by_coeff
    (p := fun x => p x ^ 2) (fun _ hx => (hp.1 _ hx).pow _) ho
  have h2 : Reg O (model q σ) := by
    have hq : ∀ x ∈ O, ContDiffAt ℝ ∞ q x := by
      intro x hx
      exact ((hp.1 x hx).pow 3).congr_of_eventuallyEq
        ((ho.eventually_mem hx).mono fun y hy => (he y hy).symm)
    exact ((cap_symbol O hσ 1).by_coeff hq ho).reg
  apply h1.agree_local ho hσ ((hp.potential_reg hs).sub h2)
  intro K hk hc
  filter_upwards [eventually_gt_atTop (2:ℝ),hp.large hk hc (eventually_gt_atTop (2:ℝ))]
    with t h h' x hx
  simp only [Pi.mul_apply,Pi.sub_apply,coeff,stretch,potential,model,cap,
    hσ.twice, mul_left_comm (p x) σ t,step_high _ h.le,step_high _ (h' x hx).le,zpow_one,
    ← he x (hk hx)]
  ring

end Corner.NormalODE
