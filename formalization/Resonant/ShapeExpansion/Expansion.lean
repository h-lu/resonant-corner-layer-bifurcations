module
public import Resonant.ShapeExpansion.Window

@[expose] public noncomputable section
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

theorem expansion (B : Block v P) : TorusExpansion v (interior B.K) B.Y B.levels
    (ShapeFrame.waves B) := by
  intro I hk hi
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between hk isOpen_interior hi
  obtain ⟨S,γ,C,ε,H⟩ := ShapeCount.levels h₂ hK
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.series B
  refine ⟨γ/16,div_pos H.ground.pos (by norm_num),ShapeTransport.coeff U,
    ShapeTransport.bounds ha.amp isOpen_interior hk hi,?_⟩
  intro i j k l J
  obtain ⟨b,hb,he⟩ := estimate H hk h₁ le_rfl hZ ha i j k l J
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with h hh ρ hr n m hn hm
  have ht := hh ρ hr n m hn hm
  exact ⟨ht.valid.regular,ht.error⟩

lemma first (H : Ready B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) (i j k l : ℕ) :
    ∃ b > 0, All B I c (fun ρ h n m =>
      WaveError (fun z x => iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
        demodulate n (ShapeFrame.waves B (ρ*Real.exp u) (h*Real.exp t) n m) z x -
          (v.φ z:ℂ)) 0) 0) i j (b*h/meridianK (B.Y ρ) h n)) := by
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.series B
  obtain ⟨b,hb,he⟩ := estimate H hk hi hc hZ ha i j k l 0
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with h hh ρ hr n m hn hm
  have ht := hh ρ hr n m hn hm
  rw [ShapeTruncate.constant,zero_add,pow_one,← mul_div_assoc] at ht
  exact ht.error

end Corner.ShapeExpansion
