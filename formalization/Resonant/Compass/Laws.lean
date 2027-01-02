module
public import Resonant.Compass.Choose

@[expose] public noncomputable section
namespace Corner.Compass
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}


def Splitting (v : Normal) (M : Cylinder) (L : Levels) (c : ℝ) :=
  ∀ K > (0 : ℝ), ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m,
    NearEnergy v M L c h n m → High h n → |L h n m true - L h n m false| ≤ b*h^K

structure Ready (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (ψ : Traveling)
    (c C : ℝ) : Prop where
  scale : S.L.potential = v.lower
  small : 0 < c
  big : 0 < C
  bands : ∀ᶠ h in 𝓝[>] (0:ℝ), BandAt v M S L c C h ∧ Choice v M L ψ c h
  laws : ∃ A > 0, ∃ ε > 0, FormSpeed.Laws v M L c A ε ∧
    ∀ h ∈ Ioo 0 ε, ∀ n m, NearEnergy v M L c h n m → TravelingAt v M L ψ (angles v M) h n m

lemma ready (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hl : Enumerates v M L) :
    ∃ S ψ c C, Ready v M S L ψ c C := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  obtain ⟨c,hc,C,hC,A,hA,h⟩ := FormSpeed.common hv hd hD hm hl hs
  obtain ⟨U,V,hβ⟩ := Envelope.plane hv hd hD hm
  obtain ⟨ψ,hψ⟩ := choose hv hβ.beta S L c C
  obtain ⟨ε,hε,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and (OpTime.regular hm.1))
  refine ⟨S,ψ,c,C,hs,hc,hC,h.mono (fun _ ha => ⟨ha.1,hψ _ ha.1⟩),
    max C A,hC.trans_le (le_max_left _ _),ε,hε,FormSpeed.together hv ?_ (fun _ hx => (hi hx).2),?_⟩
  · intro t ht
    obtain ⟨⟨hb,hg⟩,_⟩ := hi ht
    exact ⟨FormSpeed.lift_law (hb.toFine.law hv) (le_max_left _ _),
      FormSpeed.lift_form hg (le_max_right _ _) ht.1⟩
  · intro t ht n m hn
    exact traveling hm.2.1 hβ.beta (hψ t (hi ht).1.1) hn

theorem Ready.complete (H : Ready v M S L ψ c C) (ht : M.toroidal = false)
    (hl : Enumerates v M L) (hs : Splitting v M L c)
    (he : WaveExpansion v M L ψ (angles v M) c) : Waves v M L ψ := by
  obtain ⟨A,hA,ε,hε,⟨hlip,hlev,hspeed⟩,hframe⟩ := H.laws
  exact ⟨hl,fun h => by simp [ht] at h,c,H.small,A,hA,ε,hε,angles v M,hlip,
    fun t ht => ⟨hlev t ht,fun n m hn _ => hframe t ht n m hn⟩,hspeed,hs,he⟩


end Corner.Compass
