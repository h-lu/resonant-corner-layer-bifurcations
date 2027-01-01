module
public import Resonant.PulseMixed.Identity

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


lemma Envelope.standard (hh : Down H) (he : Envelope d H k G₀) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ grid H i, SquareJet d (G₀ i h) k (C*H i^(-C)) := by
  obtain ⟨c,hc,b,hb⟩ := he
  let A := |b|+1
  have hp : 0 < A := by unfold A; positivity
  have hg := Variation.Growth.power (centers hh).scale
    (show 0 < c * 2 ^ A by positivity) (-A)
  obtain ⟨C,hC,hf⟩ := hg.finish (centers hh).scale
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hf,grid_soon hh (Ioo_mem_nhdsGT one_pos)] with i hi hj hs h ht
  have hv := grid_pos hh ht
  apply square_mono (hi _ ht)
  refine le_trans ?_ (show c * 2 ^ A * H i ^ (-A) ≤ C * H i ^ (-C) from hj)
  rw [mul_assoc,Real.rpow_neg (hh.1 i).le,← div_eq_mul_inv,
    ← Real.div_rpow (by norm_num) (hh.1 i).le]
  have hh' : (2 : ℝ)/H i = (H i/2)⁻¹ := by rw [inv_div]
  rw [hh',Real.inv_rpow (half_pos (hh.1 i)).le,← Real.rpow_neg (half_pos (hh.1 i)).le]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (Real.rpow_le_rpow_of_exponent_ge hv (hs _ ht).2.le (show -A ≤ b by
    unfold A; linarith [neg_le_abs b])).trans
    (Real.rpow_le_rpow_of_nonpos (half_pos (hh.1 i)) ht.1 (neg_nonpos.mpr hp.le))

def RapidOn (d : Data N) (H : ℕ → ℝ) (G : ℕ → ℝ → Controls → Field N) :=
  ∀ K : ℝ, ∀ᶠ i in atTop, ∀ h ∈ grid H i, ∀ x ∈ d.closed,
    Bound (fun r => G i h r x) ((H i)^K)

include q₀ c₀
theorem initial (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀) : RapidOn B.d p.H (levels p B.d A₀ R₁ D 0) := by
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have hh := q₀.built.1
  filter_upwards [PulseMatch.flat q₀ c₀ hv hu hγ hr (n+1),
    (centers hh).down.eventually (on_power one_pos n),(centers hh).scale]
    with i hi hp hs h ht x hx
  simp only [levels,logD,iteratedDeriv_zero,Real.exp_zero,mul_one]
  apply (hi h ht x hx).mono
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) hs.2 hn.le)
  simpa only [centers,one_mul,← Nat.cast_succ,Real.rpow_natCast] using hp h ht


end Corner.PulseMixed
