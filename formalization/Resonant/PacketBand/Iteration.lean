module
public import Resonant.PacketBand.Denominator

@[expose] public noncomputable section
namespace Corner.PacketBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

open PacketTrace (coeff)

lemma scalar_bound {u v c : ℝ} (hc : |c| ≤ M) (hh : h ∈ Ioc (0:ℝ) 1) :
    (c * (h*u + h^2*v))^2 ≤ 2*(M*h)^2 * (u^2+v^2) := by
  have hs : (h*v)^2 ≤ v^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh.1.le hh.2)
  have he : (u + h*v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-h*v)]
  rw [show c*(h*u+h^2*v) = (c*h)*(u+h*v) by ring,mul_pow]
  apply le_trans (mul_le_mul
    (show (c*h)^2 ≤ M^2*h^2 by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (hc.trans (le_abs_self _))) (sq_nonneg _))
    he (sq_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem iterate (A : SurfaceSpec.Expansion s) (hk : IsCompact P) (hj : IsClosed J)
    (hs : Phase B P S) (hd : Divide B P J b₀) (ha : Amp B P J a₀) (k : ℕ) :
    ∃ C > 0, ∀ p ∈ P, ∀ h ∈ Ioc (0:ℝ) 1, ∀ θ M, ∀ I : Finset ℕ, ∀ t : ℕ → ℝ,
      (∀ i ∈ I, Separates A S J b₀ p h M i (t i)) →
      ∑ i ∈ I, (coeff A i (packet a₀ S p (t i) h θ))^2 ≤ C*(M*h)^(2*k) := by
  induction k generalizing a₀ with
  | zero =>
    obtain ⟨C,hC,h₀⟩ := sample_bound A hk ha.reg hs
    refine ⟨C,hC,fun p hp h _ θ M I t ht => ?_⟩
    simpa using h₀ p hp h θ I t (fun i hi => (ht i hi).1)
  | succ k ih =>
    have hb := ha.quotient hj hd
    obtain ⟨h₁,h₂⟩ := hb.stable hs hj s
    obtain ⟨C,hC,hc⟩ := ih h₁
    obtain ⟨D,hD,hc'⟩ := ih h₂
    refine ⟨2*(C+D),by positivity,fun p hp h hh θ M I t ht => ?_⟩
    let u i := coeff A i (packet (step₁ B ρ (a₀/b₀) S) S p (t i) h (θ+π/2))
    let v i := coeff A i (packet (step₂ B ρ (a₀/b₀)) S p (t i) h θ)
    have he (i) (hi : i ∈ I) :
        (coeff A i (packet a₀ S p (t i) h θ))^2 ≤ 2*(M*h)^2 * ((u i)^2+(v i)^2) := by
      obtain ⟨c,hc,he⟩ := hd.clear ha hp (ht i hi)
      have hr := (ht i hi).1
      have eq : coeff A i (packet a₀ S p (t i) h θ) = c * (h*u i+h^2*v i) :=
        coeff_step A i (hb.reg.fixed hp hr) (hs.fixed hp) (h₁.reg.fixed hp hr)
          (h₂.reg.fixed hp hr) hh.1 θ he
      rw [eq]
      exact scalar_bound hc hh
    refine (Finset.sum_le_sum he).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hc p hp h hh (θ+π/2) M I t ht)
      (hc' p hp h hh θ M I t ht)) (by positivity)).trans_eq ?_
    rw [Nat.mul_succ,pow_add]
    ring

end Corner.PacketBand
