module
public import Resonant.ShapeTruncate.Match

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

structure Index (B : Block v P) (I : Set ℝ) (c : ℝ) where
  ρ : ℝ
  h : ℝ
  n : ℕ
  m : ℕ
  shape : ρ ∈ I
  near : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m
  high : High h n

def regime (B : Block v P) (I : Set ℝ) (c : ℝ) : Regime (Index B I c) :=
  ⟨comap Index.h (𝓝[>] 0),Index.h,tendsto_comap⟩

def All (B : Block v P) (I : Set ℝ) (c : ℝ) (f : ℝ → ℝ → ℕ → ℕ → Prop) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ I, ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
    High h n → f ρ h n m

lemma all {f : ℝ → ℝ → ℕ → ℕ → Prop}
    (h : ∀ᶠ a in (regime B I c).l, f a.ρ a.h a.n a.m) : All B I c f := by
  filter_upwards [eventually_comap.mp h] with t ht ρ hr n m hn hm
  exact ht ⟨ρ,t,n,m,hr,hn,hm⟩ rfl

lemma core (H : Ready B K S γ C ε) (hi : I ⊆ interior K) (hc : c ≤ γ/16) :
    Core v I γ Index.ρ (regime B I c) Index.n Index.m :=
  ShapeZone.core H (hi.trans interior_subset) hc (Eventually.of_forall Index.shape)
    (Eventually.of_forall Index.near) (Eventually.of_forall Index.high)

theorem estimate (H : Ready B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l J : ℕ) :
    ∃ b > 0, All B I c (fun ρ h n m =>
      Estimate (remainder B U J ρ h n m) i j k l (b*(h/meridianK (B.Y ρ) h n)^(J+1))) := by
  obtain ⟨b,hb,he⟩ := ShapeTruncate.short (core H hi hc) hk hi H hZ ha i j k l (J+1)
  refine ⟨b,hb,all ?_⟩
  filter_upwards [he,(regime B I c).pos] with a ha' hh
  rw [ShapeTruncate.match_remainder B ha.ground hh,step_eq hh.ne'] at ha'
  exact ha'

end Corner.ShapeExpansion
