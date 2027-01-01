module
public import Resonant.SliceForm.Weak

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

def Fibre (T : Collar d) (D : Set (E N)) (v : Normal) (χ : Line) (U : Family N) (δ K h : ℝ) :=
  ∀ y ∈ d.surface, ∀ ψ, ClassicalField d ψ → ∀ l ≤ δ,
    let u := rest T D v χ h ψ
    δ * mass d y (trace d y u) - K*h^2 * slice d y (Virial.moment d h ψ) ≤
      slice d y (Virial.weak d U h l ψ u)

theorem fibre (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hu : Reference v d D U) (hχ : Cutoff χ d.r₀ a) :
    ∃ δ > 0, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Fibre T D v χ U δ K h := by
  obtain ⟨δ,hδ,K,hK,hr⟩ := radial hv hd T hl hu hχ
  obtain ⟨L,hL,ht⟩ := estimate hv hd T hl hχ (half_pos hδ)
  obtain ⟨B,hb⟩ := metric_bound hd T
  obtain ⟨C,hc⟩ := Virial.bounds hd T
  obtain ⟨c,_,c₀,_,hs⟩ := Counting.lower hd hu.1 hu.2.2.1
  refine ⟨δ/2,by positivity,K + L*((1+B*d.r₀)^2 + 1) + cost B C,
    by unfold cost; positivity,?_⟩
  filter_upwards [hr,ht,hs] with h hr ht hs y hy ψ hψ l he
  intro u
  have hw : ClassicalField d u := rest_reg hv hd T hl hχ.cut hs.pos hψ
  have hi := integrated hs hb hc hy hψ hw l
  have hj := hr _ hy _ hψ _ (he.trans (half_le_self hδ.le))
  have hk := ht _ hy _ hψ
  have hm := mass_le hd hy hψ h
  have hn := mul_le_mul_of_nonneg_left (energy_nonneg hd hy h (trace d y u)) hδ.le
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ K*h^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (size_le hd hb hy hψ h) hm)
    (show 0 ≤ L*h^2 by positivity)
  dsimp only [u] at hi hj hk hn ⊢
  linarith only [hi,hj,hk,hn,h₁,h₂]


end Corner.SliceForm
