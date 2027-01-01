module
public import Resonant.Slope.Form

@[expose] public noncomputable section
namespace Corner.Slope
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}

lemma positive (hh : Down p.H) (i : ℕ) : 0 < p.nu i := by
  rw [Annulus.nu_eq _ (hh.1 i)]
  exact pow_pos (hh.1 i) _

lemma ratio (hh : Down p.H) (i : ℕ) : p.nu i * p.H i ^ p.D₀ = p.S i := by
  rw [Pulses.nu,mul_assoc,← Real.rpow_add (hh.1 i),neg_add_cancel,Real.rpow_zero,mul_one]

lemma jet_control {F : Controls → Field N} (hc : 0 ≤ C) (hf : SquareJet B.d F 0 C) :
    Bound (fun r => restrict B (F r)) C := by
  intro r hr
  have he := hf r hr
  constructor
  · refine Corner.Complement.sup (restrict_real (B := B)
      (fun _ hx => (he.1 _ hx).continuousAt.continuousWithinAt)) hc ?_
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,SupLE] using he.2.1
  intro u hu
  obtain ⟨w,hw,hb⟩ := he.2.2 u hu
  refine ⟨restrict B w,PulsePrep.variation B hw,Corner.Complement.sup
    (restrict_real (B := B) (fun _ hx => (hw.1 _ hx).continuousAt.continuousWithinAt)) hc ?_⟩
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,SupLE] using hb

def rest (B : Base N) (p : Pulses N) (A₀ : Past N) (j i : ℕ) (r : Controls) :=
  (p.nu i)⁻¹ • restrict B (PulsePrep.err p B.d A₀ i j (p.H i) r)

lemma rest_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (j : ℕ) (b : ℝ) : Rate p.H (rest B p A₀ j) b := by
  have hh := q.built.1
  obtain ⟨C,hC,hb⟩ := q.err_jet B.ok 0 j
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hb,PulsePrep.absorb hh C (-p.D₀ + b)] with i hi he
  have hp := hh.1 i
  have hn := positive hh i
  have hv := jet_control (B := B) (by positivity) (hi _ (PulsePrep.middle hh i))
  rw [Real.rpow_add hp,← mul_assoc,← Pulses.nu] at he
  have hz := hv.map ((p.nu i)⁻¹ • ContinuousLinearMap.id ℝ (X B))
  refine hz.mono ?_
  rw [one_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le]
  calc
    _ ≤ ((p.nu i)⁻¹ * 1) * (p.nu i * p.H i ^ b) := by
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = _ := by rw [mul_one,inv_mul_cancel_left₀ hn.ne']


end Corner.Slope
