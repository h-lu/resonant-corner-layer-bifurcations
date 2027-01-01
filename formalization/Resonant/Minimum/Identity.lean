module
public import Resonant.Minimum.Terms

@[expose] public noncomputable section
namespace Corner.Minimum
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
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope

def Matches (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) :=
  ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
    let w := move r u a
    (Ξ i w).m =ᶠ[𝓝 0] objective B p A₀ Ξ κ i w

def Formula (p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N)
    (g y c : ℕ → Controls → Line) (σ : ℕ → ℝ) (G : ℕ → Controls → Line) :=
  ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
    let w := move r u a
    (Ξ i w).m =ᶠ[𝓝 0] fun t =>
      terms (p.nu i) (Ξ i w).b (g i w) (y i w) (c i w) t + σ i^3 * G i w t

lemma local_identity (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hm : Matches B p A₀ Ξ κ) (hs : Stretch p σ)
    (ho : Origin hh (fun i r => stretchArg B p A₀ Ξ κ σ i r 0))
    (ht : Track hh (fun i r t => stretchArg B p A₀ Ξ κ σ i r (σ i*t))) :
    ∃ G, Control.Cubic hh p.nu σ G ∧
      Formula p Ξ (direct B p A₀ Ξ) (projection B p A₀ Ξ) (quadratic B p A₀ Ξ) σ G := by
  obtain ⟨Q,hQ,he⟩ := Dilation.physical (A := X B)
  let G := fun i r t => (height B p Ξ κ i r t)^2 * Q (stretchArg B p A₀ Ξ κ σ i r t)
  have ha := (height_track ch hh κ).clock hs.small.poly
  have hg : Track hh (fun i r t => G i r (σ i*t)) := by
    have hv : Origin hh (fun i r => stretchArg B p A₀ Ξ κ σ i r (σ i*0)) := by
      simpa only [mul_zero] using ho
    simp only [G,sq]
    exact (ha.mul ha).mul (ht.map hQ hv)
  refine ⟨G,⟨hs.small,hs.ratio,hg⟩,?_⟩
  have hp : Poly p.H (fun i r => stretchArg B p A₀ Ξ κ σ i r 0) := by
    simpa only [mul_zero] using ht.start
  filter_upwards [hm,ho.germ hp he,Drift.open_slices ch hh,(param_track ch hh κ).regular]
    with i hi hj hk hl r u hr hu
  filter_upwards [hi r u hr hu,hj r u hr hu,hk r u hr hu,hl r u hr hu] with a hc hb hd hv
  let w := move r u a
  have hcont : ContinuousAt (stretchArg B p A₀ Ξ κ σ i w) 0 :=
    (Dilation.shrink_reg.continuous.continuousAt.comp
      (hv.continuousAt.prodMk_nhds continuousAt_const)).prodMk_nhds continuousAt_const
  filter_upwards [hc,hcont.eventually hb,hd] with t h₁ h₂ h₃
  rw [h₁]
  have h₄ := h₂ (p.H i^κ) (mass B Ξ i w t) ((Ξ i w).b t)
    (inverse B p A₀ Ξ i w t) (vector B Ξ i w t) (Slope.source B p A₀ i w t)
    (pair B (vector B Ξ i w t)) (Real.rpow_pos_of_pos (hh.1 i) _).ne'
    h₃.positive.ne' (hs.pos i).ne' rfl
  rw [algebra _ _ _ _ _ _ (Slope.positive hh i).ne'] at h₄
  exact h₄



theorem expansion (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ho : CoreOrigin B p A₀ Ξ κ q.built.1) (hm : Matches B p A₀ Ξ κ) :
    ∃ σ G, Control.Cubic q.built.1 p.nu σ G ∧
      Formula p Ξ (direct B p A₀ Ξ) (projection B p A₀ Ξ) (quadratic B p A₀ Ξ) σ G := by
  have hh := q.built.1
  obtain ⟨σ,hs,hb⟩ := stretch hh (block_poly hh ch hf (forcing q hv hl hu hL hγ ch) κ)
  obtain ⟨h₁,h₂⟩ := argument hh ch ho hs hb
  exact ⟨σ,local_identity hh ch hm hs h₁ h₂⟩


end Corner.Minimum
