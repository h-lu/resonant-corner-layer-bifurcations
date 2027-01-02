module
public import Resonant.ShapeTail.Majorant

@[expose] public noncomputable section
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

lemma cut_one (h₀ : Chosen P K S θ α) (n : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i ∈ Finset.range n, θ (h / α i) = 1 := by
  refine (eventually_all_finset (Finset.range n)).mpr fun i _ => ?_
  have hh : Tendsto (fun h : ℝ => h / α i) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const (α i)
  exact hh.eventually h₀.cut.2.2.1

lemma finite_eq (he : ∀ i ∈ Finset.range n, θ (h / α i) = 1)
    (P : Revolution) (S : ℕ → Profile) (ρ z x : ℝ) :
    ShapeCut.rad P (S 0) (ρ,x) z + finite P S θ α ρ h n (0,0,z,x) =
    ShapeTaylor.trunc (n+1) S (ρ,x) (radius P ρ x*z) h := by
  rw [ShapeTaylor.trunc_at,Finset.sum_range_succ',add_comm]
  simp only [pow_zero,one_mul,finite]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [term,sumTerm,scaledTerm,Real.exp_zero,mul_one,he i hi,one_mul]
  rfl

lemma value (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ z, |z| ≤ 8*Rlog h → ∀ x,
    |raw P S θ α ρ h z x - 2 * ShapeTaylor.trunc (2*(n+1)+1) S (ρ,x)
      (radius P ρ x*z) h| ≤ 2 * h^n := by
  filter_upwards [(cut_one h₀.toChosen (2*(n+1))).filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT one_pos] with h he hh ρ hr z hz x
  have ht := (estimate h₀ hs hf hk hr hh hz x (2*(n+1))).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,tail,origin_eq] at ht
  have hu : h^(half (2*(n+1))) ≤ h^n := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
    simp only [half,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith
  rw [ShapeSum.raw,← finite_eq he,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (ht.trans hu) two_pos.le

end Corner.ShapeTail
