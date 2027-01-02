module
public import Resonant.PoleCount.Select

@[expose] public noncomputable section
namespace Corner.PoleCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

def Excluded (G : Block v P) (K : Set ℝ) :=
  ∀ (x : ℝ) (R : Regime ℕ) [R.l.NeBot] (N D : ℕ → ℕ) (s : ℝ) (σ : Bool)
    (Y T : ℕ → ℝ), Double G K x R N D s σ Y T → False

lemma single (H₀ : Local G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (bad G K ε σ) x) (hp : PoleGap.Protected v (G.Y x) (G.levels x))
    (he : Excluded G K)
    {R : Regime ℕ} {N D : ℕ → ℕ}
    (hc : ModeGap.Along R (G.levels x) N D) (ht : ModeGap.Track R v (G.Y x) N D s)
    (h₁ : s = 1/4 ∨ s = 3/4) :
    ∀ᶠ i in R.l, (R.h i)^8 ≤ |number G σ x (R.h i) (N i) (D i)| := by
  by_contra! hh
  obtain ⟨V,hV⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hh)
  have hv : (V:Filter ℕ) ≤ R.l := hV.trans inf_le_left
  let R' : Regime ℕ := ⟨V,R.h,R.down.mono_left hv⟩
  have : R'.l.NeBot := inferInstanceAs (NeBot (V:Filter ℕ))
  have hu : ModeGap.Along R' (G.levels x) N D := hc.filter_mono hv
  obtain ⟨S,H⟩ := PoleGap.setting (H₀.inside hx) hs
  obtain ⟨t,hd⟩ := ModeGap.track H hu ⟨V,rfl⟩
  have hf : t = s := tendsto_nhds_unique (hd.ratio G.cal.a_pos)
    ((ht.ratio G.cal.a_pos).mono_left hv)
  subst t
  obtain ⟨Y,T,hY⟩ := select H₀ hx hs hn hp hu hd h₁
    ((hV.trans inf_le_right) (by simp [R']))
  exact he x R' N D s σ Y T hY

lemma interactions (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) (he : Excluded G K) :
    ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (G.Y x) →
      Interaction v (G.Y x) (G.levels x) (ShapeFrame.waves G x) := by
  obtain ⟨ε,C,j,h₀⟩ := local_data hi hk
  filter_upwards [PoleGap.protected_ae hi hk,neighbors (bad G K ε true),
    neighbors (bad G K ε false)] with x hp hn₁ hn₂ hx hs
  obtain ⟨S,D₀⟩ := PoleGap.setting (hk hx) hs
  refine ModeSign.interaction D₀ ⟨1,one_pos,?_⟩
  intro R _ N D s hc ht h₁
  have ha := single h₀ hx hs hn₁ (hp hx hs) he hc ht h₁
  have hb := single h₀ hx hs hn₂ (hp hx hs) he hc ht h₁
  filter_upwards [ha,hb] with i hi hj
  rw [ModeSign.Safe,one_mul]
  exact ⟨hi,hj⟩

theorem analysis (hv : Calibrated v) (hf : TorusFamily P)
    (he : ∀ (G : Block v P) K, ShapeInterval P.I K → K ⊆ interior G.K → Excluded G K) :
    TorusAnalysis v P :=
  SlowWindow.analysis hv hf fun G K hi hk => interactions hi hk (he G K hi hk)

end Corner.PoleCount
