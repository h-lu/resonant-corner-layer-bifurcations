module
public import Resonant.ShapePeel.Source
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}

lemma uniform_diff (d : ShapeSlide.Domain I K) (hu : Radial I U) (n : ℕ) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ ρ ∈ K, ∀ x, ContDiffAt ℝ n (U (ρ,x)) r := by
  have hc := d.compact.prod (isCompact_Icc (a := 0) (b := period))
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ K ×ˢ Icc 0 period, ContDiffAt ℝ n (U p) r := by
    apply hc.eventually_forall_of_forall_eventually
    intro p hp
    have ha := (hu.smooth p ⟨d.inside hp.1,trivial⟩).of_le (show (n:ℕ∞ω) ≤ ∞ by simp)
    have ht : Tendsto Prod.swap (𝓝 ((0:ℝ),p)) (𝓝 (p,0)) := continuous_swap.tendsto _
    filter_upwards [ht.eventually (ha.eventually (by simp))] with q hq
    exact hq.comp (f := fun t => (q.2,t)) q.1 (by fun_prop)
  filter_upwards [he] with r he ρ hr x
  obtain ⟨y,hy,hxy⟩ := (show Function.Periodic (fun t => U (ρ,t)) period from
    hu.periodic _ (d.inside hr)).exists_mem_Ico₀ Meridian.positive x
  rw [hxy]
  exact he (ρ,y) ⟨hr,Ico_subset_Icc_self hy⟩

def poly (f : Line) (n : ℕ) (r : ℝ) :=
  ∑ j ∈ Finset.range n, r^j * (iteratedDeriv j f 0 / j.factorial)

lemma poly_bound (h₀ : ContDiffAt ℝ ∞ f 0)
    (hs : ∀ t, |t| ≤ |r| → ContDiffAt ℝ (n+1) f t ∧ |iteratedDeriv (n+1) f t| ≤ C) :
    |f r - poly f (n+1) r| ≤ C*|r|^(n+1) := by
  by_cases hr : 0 = r
  · subst r
    simp [poly,Finset.sum_range_succ']
  have hsub : uIcc 0 r ⊆ Icc (-|r|) |r| :=
    uIcc_subset_Icc (abs_le.mp (by simp)) (abs_le.mp le_rfl)
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hr
    (f := f) (fun t h => (hs t (abs_le.mpr (hsub h))).1.contDiffWithinAt)
  have hp : poly f (n+1) r = taylorWithinEval f n (uIcc 0 r) 0 r := by
    rw [poly,taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hr)
      (h₀.of_le (by simp)) left_mem_uIcc,smul_eq_mul,sub_zero]
    ring
  rw [hp,he,abs_div,abs_mul,sub_zero,abs_pow,Nat.abs_cast]
  apply le_trans (div_le_self (by positivity)
    (show (1:ℝ) ≤ (↑(n+1).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (n+1)))
  exact mul_le_mul_of_nonneg_right (hs t (abs_le.mpr (hsub ⟨ht.1.le,ht.2.le⟩))).2 (by positivity)

lemma uniform_poly (d : ShapeSlide.Domain I K) (hu : Radial I U) (n : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ ρ ∈ K, ∀ x r, |r| < δ →
      |U (ρ,x) r - poly (U (ρ,x)) n r| ≤ C*|r|^n := by
  obtain ⟨C,hC,hb⟩ := ShapeSlide.uniform d (hu.derivatives n)
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp ((uniform_diff d hu n).and hb)
  refine ⟨C,hC,δ,hδ,fun ρ hr x r h => ?_⟩
  have hd (t : ℝ) (ht : |t| ≤ |r|) :
      ContDiffAt ℝ n (U (ρ,x)) t ∧ |iteratedDeriv n (U (ρ,x)) t| ≤ C := by
    have ha := he (show t ∈ ball (0:ℝ) δ by simpa [mem_ball,Real.dist_eq] using ht.trans_lt h)
    exact ⟨ha.1 ρ hr x,(ha.2 ρ hr x).2⟩
  cases n with
  | zero => simpa [poly] using (hd r le_rfl).2
  | succ n =>
    apply poly_bound _ hd
    exact (hu.smooth (ρ,x) ⟨d.inside hr,trivial⟩).comp (f := fun t => ((ρ,x),t)) 0
      (by fun_prop)

def jet (U : Profile) (n : ℕ) : Profile :=
  fun p z => z^n * (iteratedDeriv n (U p) 0 / n.factorial)

lemma jet_zero (U : Profile) (p : Plane) (z : ℝ) : jet U 0 p z = U p 0 := by
  simp [jet]

lemma jet_one (U : Profile) (p : Plane) (z : ℝ) : jet U 1 p z = z * deriv (U p) 0 := by
  simp [jet,iteratedDeriv_one]

lemma slide_source (ho : IsOpen I) (hu : Radial I U) :
    Source I (slide U) (jet U) := by
  constructor
  · intro n
    have h := ((Growing.monomial ho n).mul (Growing.fixed (hu.cut n)) ho).scale_by ho
      (↑n.factorial)⁻¹
    refine ⟨_,h.congr ho ?_⟩
    intro p _ z
    simp only [jet,Pi.mul_apply,NormalODE.coeff,Function.uncurry]
    ring
  intro K d n
  obtain ⟨C,hC,δ,hδ,hb⟩ := uniform_poly d hu n
  apply (size_of_estimate (U := fun p r => U p r - poly (U p) n r) hC hδ n hb).congr
  apply Eventually.of_forall
  intro y
  simp only [slide,poly,sample,jet,Pi.sub_apply,mul_pow,mul_assoc]

end Corner.ShapePeel
