module
public import Resonant.NormalODE.Branches

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O S : Set X} {F G U Y : X → Line} {m n : ℤ} {p q : X → ℝ}
    {s σ t : ℝ} {v : Normal} {V : Line}


/-- At either end this is exactly the reciprocal of the absolute coordinate. -/
def invTail (s : ℝ) := cap 1 (-1) s + cap (-1) (-1) s

lemma invTail_eq (hσ : Side σ) (ht : 2 < t) : invTail (σ*t) = t⁻¹ := by
  rcases hσ with rfl|rfl
  · simp only [invTail,cap,one_mul,neg_one_mul,neg_neg,step_low _ (by linarith : -t ≤ 1),
      step_high _ ht.le,zero_add,zpow_neg_one]
  simp only [invTail,cap,one_mul,neg_one_mul,step_low _ (by linarith : -t ≤ 1),
    step_high _ ht.le,add_zero,zpow_neg_one]

lemma invTail_bound (ho : IsOpen O) : Both O (-1) (fun _ => invTail) := by
  intro σ hσ
  refine (cap_symbol O hσ (-1)).agree ho hσ ?_ ?_
  · have hh : ContDiff ℝ ∞ invTail := (cap_inf 1 (-1)).add (cap_inf (-1) (-1))
    exact fun _ _ _ => hh.contDiffAt.comp _ contDiffAt_snd
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x _
  rw [invTail_eq hσ ht,cap,Side.twice hσ,step_high _ ht.le,zpow_neg_one]

def quotient (q : X → ℝ) (F : X → Line) :=
  coeff (fun x => (2*q x)⁻¹) * ((fun _ : X => invTail) * F)

lemma quotient_bound (ho : IsOpen O) (hq : Positive O q) (hf : Both O m F) :
    Both O (m-1) (quotient q F) := by
  have hp (x : X) (hx : x ∈ O) : ContDiffAt ℝ ∞ (fun x => (2*q x)⁻¹) x :=
    (contDiffAt_const.mul (hq.1 _ hx)).inv (mul_ne_zero two_ne_zero (hq.2 _ hx).ne')
  rw [show m-1 = -1+m by ring]
  exact ((invTail_bound ho).mul hf ho).by_coeff hp ho

lemma reg_act (hu : Reg O U) (hy : Reg O Y) : Reg O (act U Y) := by
  intro x hx t
  exact (hy.line 2 x hx t).neg.add ((contDiffAt_const.mul (hu _ hx t)).mul (hy _ hx t))

lemma first_remainder (ho : IsOpen O) (hq : Positive O q) (hu : LinearEnds O q U)
    (hf : Both O m F) (hm : m ≤ 1) : Both O (-1) (F - act U (quotient q F)) := by
  let Y := quotient q F
  have hy : Both O (m-1) Y := quotient_bound ho hq hf
  intro σ hσ
  have h₁ := ((hu σ hσ (-m)).mul (hy σ hσ) ho).by_coeff
    (p := fun _ => (2:ℝ)) (fun _ _ => contDiffAt_const) ho
  rw [show -m + (m-1) = -1 by ring] at h₁
  have h₂ : Symbol O σ (-1) (rd Y 2) := (hy.line 2 σ hσ).mono (by omega)
  apply (h₂.minus h₁ ho).agree ho hσ
    (hf.reg.sub (reg_act (hu.symbol hq ho).reg hy.reg))
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x hx
  have ht' : 0 < t := by linarith
  have he : 2*model q σ x (σ*t)*Y x (σ*t) = F x (σ*t) := by
    simp only [model,coeff,Pi.mul_apply,Y,quotient,invTail_eq hσ ht,
      cap,Side.twice hσ,step_high _ ht.le,zpow_one]
    have hq' := hq.2 x hx
    field_simp
  change iteratedDeriv 2 (Y x) (σ*t) - 2*((U x (σ*t)-model q σ x (σ*t))*Y x (σ*t)) =
    F x (σ*t) - (-iteratedDeriv 2 (Y x) (σ*t)+2*U x (σ*t)*Y x (σ*t))
  linarith only [he]


variable [FiniteDimensional ℝ X]

lemma solve_bounded (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O)
    (hp : Positive O p) (hq : Positive O q) (hpq : ∀ x ∈ O, p x ^ 3 = q x)
    (hf : Both O m F) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∃ Y, Both O (m-1) Y ∧ ∀ x ∈ O, act (potential V p) Y x = F x := by
  obtain ⟨v,hv⟩ := normalProfiles
  have ht := (hv.2.2.2.1 V hV).2.2.2
  have hu := hp.ends ho hV.smooth ht hpq
  have hr := first_remainder ho hq hu hf hm'
  obtain ⟨Z,hz,he⟩ := small hV hn ho hp hr le_rfl
  have hy := quotient_bound ho hq hf
  refine ⟨quotient q F + Z,hy.plus (hz.mono (by omega)) ho,fun x hx => ?_⟩
  rw [act_sum hy.reg hz.reg _ hx,Pi.add_apply]
  have h : act (potential V p) Z x = (F - act (potential V p) (quotient q F)) x :=
    funext (he x hx).2.2
  rw [h,Pi.sub_apply,add_sub_cancel]

lemma solve_branch (hv : Calibrated v) (hs : Split O S) (hp : Positive O p)
    (hq : Positive O q) (hpq : ∀ x ∈ O, p x ^ 3 = q x)
    (hf : Both O m F) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∃ Y, Both O (m-1) Y ∧ ∀ x ∈ O, act (branch v S p) Y x = F x := by
  obtain ⟨Y,hy,ey⟩ := solve_bounded hv.lower hv.no_zero hs.yes
    (hp.restrict inter_subset_left) (hq.restrict inter_subset_left) (fun _ hx => hpq _ hx.1)
    (hf.restrict inter_subset_left) hm hm'
  obtain ⟨Z,hz,ez⟩ := solve_bounded hv.upper (upper_regular hv) hs.no
    (hp.restrict sdiff_subset) (hq.restrict sdiff_subset) (fun _ hx => hpq _ hx.1)
    (hf.restrict sdiff_subset) hm hm'
  refine ⟨blend S Y Z,Both.paste hs hy hz (fun _ hx => ite_eq_left hx.2)
    (fun _ hx => ite_eq_right hx.2),fun x hx => ?_⟩
  by_cases ht : x ∈ S
  · simp only [act,branch,blend,ite_eq_left ht]; exact ey x ⟨hx,ht⟩
  simp only [act,branch,blend,ite_eq_right ht]; exact ez x ⟨hx,ht⟩

end Corner.RefBuild
