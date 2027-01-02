module
public import Resonant.ShapeTail.Value
public import Resonant.JetPull.Cancel

@[expose] public noncomputable section
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum
variable {n m : ℕ}

lemma exact_error (hv : Calibrated v) (H : Realization P ρ d g) (hl : Label d Λ)
    (hi : torus P ρ g ⊆ Λ) (hu : Reference v d Λ U) (hA : Expansion v d Λ U A)
    (hs : Profiles v P S) (n : ℕ) (x φ h s : ℝ) :
    Z d U h (d.atR (foot P ρ g x φ) (h*s)) -
      2 * ShapeTaylor.trunc (n+1) S (ρ,x) s h =
    jetError d U A n h (foot P ρ g x φ) s := by
  simp only [jetError,ShapeTaylor.trunc_at,ShapeMatch.identify hv H hl hi hu hA hs]

theorem physical (hv : Calibrated v) (H : Realization P ρ d g) (hl : Label d Λ)
    (hi : torus P ρ g ⊆ Λ) (hu : Reference v d Λ U)
    (h₀ : Selection P K S θ α) (hs : Profiles v P S) (hk : K ⊆ P.I)
    (hr : ρ ∈ K) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, |z| ≤ 8*Rlog h → ∀ x φ, |h * (radius P ρ x*z)| ≤ Real.sqrt h →
    |raw P S θ α ρ h z x - Z d U h (d.atR (foot P ρ g x φ) (h * (radius P ρ x*z)))| ≤
      h^n := by
  obtain ⟨A,hA⟩ := hu.2.2.2.1
  filter_upwards [value h₀ hs H.family hk (n+1),JetPull.error_value hA (n+1),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with h hv' he hh z hz x φ hshort
  have hj := he _ (H.surface x φ) _ hshort
  rw [← exact_error hv H hl hi hu hA hs] at hj
  have ht := hv' _ hr _ hz x
  refine le_trans ?_ (le_trans (add_le_add ht hj) ?_)
  · rw [← sub_sub_sub_cancel_right (raw P S θ α ρ h z x)
      (Z d U h (d.atR (foot P ρ g x φ) (h * (radius P ρ x*z))))
      (2 * ShapeTaylor.trunc (2*(n+1+1)+1) S (ρ,x) (radius P ρ x*z) h)]
    exact abs_sub ..
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (show 3*h ≤ 1 by linarith [hh.2]) (pow_nonneg hh.1.le n)]

end Corner.ShapeTail
