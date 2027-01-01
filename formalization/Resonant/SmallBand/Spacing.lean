module
public import Resonant.ShapePotential.Bounds
public import Resonant.Passage.Count

@[expose] public noncomputable section
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}

def offset (v : Normal) (h : ℝ) (m : ℕ) := v.a - (h*m)^2

def threshold (E D : ℝ) := E + (D * (2*E))^2

lemma spacing (hk : k < n) (hr : 0 < ρ) :
    ρ * n ≤ (ρ*n)^2 / ρ - (ρ*k)^2 / ρ := by
  rw [← sub_div,le_div_iff₀ hr]
  have h₀ : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
  have he : (n:ℝ) ≤ (n:ℝ)^2 - (k:ℝ)^2 := by
    nlinarith [show (0:ℝ) ≤ k by positivity]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ρ)]

lemma distinct (hk : k < n) (hr : 0 < ρ) (hd : ρ⁻¹ ≤ D) (hh : 0 < h)
    (hk' : |(h*ρ*k)^2 - a| ≤ E*h^2)
    (hn' : |(h*ρ*n)^2 - a| ≤ E*h^2) :
    |a| ≤ threshold E D * h^2 := by
  have he : (ρ*n)^2 - (ρ*k)^2 ≤ 2*E := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    linarith only [(abs_le.mp hn').2,(abs_le.mp hk').1]
  have hx : ρ*n ≤ D * (2*E) := by
    have hi := spacing hk hr
    rw [← sub_div,div_eq_inv_mul] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left he (inv_pos.mpr hr).le).trans
      (mul_le_mul_of_nonneg_right hd (by
        have := (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast hk.le) hr.le)
        exact (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) this 2)).trans he)))
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2) (sq_nonneg h)
  rw [threshold,abs_le]
  constructor <;> linarith only [abs_le.mp hn',hy,sq_nonneg (h*ρ*n),sq_nonneg (h*(D*(2*E)))]

open ShapeSpeed

lemma window (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1)
    (ht : |B.levels ρ h n m τ| ≤ h^3) :
    |(h*ρ*n)^2 - offset v h m| ≤ (coefficient S γ C + 1)*h^2 := by
  have he := (H.band (c := γ/8) (n := n) (m := m) le_rfl
    ⟨Or.inl rfl,Or.inr ⟨τ,ht.trans hc⟩⟩ τ).bound
  change |B.levels ρ h n m τ - (-v.a + (h*ρ*n)^2 + (h*m)^2)| ≤ _ at he
  rw [offset,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp ht,mul_le_mul_of_nonneg_right hh (sq_nonneg h)]

end Corner.SmallBand
