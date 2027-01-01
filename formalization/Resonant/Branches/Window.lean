module
public import Resonant.Branches.Endpoint
public import Resonant.Branches.Sequence

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

variable {A θ : ℝ} {M : ℕ}

def Slices (d : Data N) (D : Set (E N)) (A : ℝ) (M : ℕ) (θ h p : ℝ) (χ : ScalarChart N) :=
  ∀ t : ℝ, |t| ≤ h^p →
    ExactSlice d D A M θ (timeH h t) (fun y => y^2 = -χ.m t) (χ.u t)

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma branches (he : Slices B.d D A M θ h p (localChart B U j h K F W)) :
    let χ := localChart B U j h K F W
    Branches B.d D A M θ h (h^p) j χ.m χ.u := by
  obtain ⟨b,hb⟩ := s.shape.peak
  refine ⟨s.embeds,fun t ht => ⟨s.m_smooth ht,s.shape.negative ht,he t ht,fun _ hy =>
    s.signed (ht.trans s.room.le) hy⟩,s.shape.left,s.shape.right,b,hb.inside,hb.strict,?_,
    s.crossing hb,s.folds hb⟩
  exact fun hn _ ht => (hb.maximal ht).trans_lt hn

lemma scalar (he : Slices B.d D A M θ h p (localChart B U j h K F W)) :
    ScalarWindow B.d D U A M θ h L A₀ T p h (localChart B U j h K F W) := by
  obtain ⟨hi,h₁,h₂,h₃⟩ := s.data.rect.spectrum.start
  refine ⟨⟨j,hi,s.branches he⟩,s.positive,h₁,h₂,h₃,s.centers,fun t ht => ?_⟩
  obtain ⟨hm,hg,_,hc,hs,hp,ha,hd⟩ := s.data.conclusions t (ht.trans s.room.le)
  exact ⟨hm,hg,s.roots ht,hc.trans s.size.accuracy,hs,hp,ha.trans s.size.accuracy,
    hd.trans s.size.accuracy⟩

end Local

variable {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N}

lemma FamilyBounds.scalar (s : FamilyBounds B U H J L A₀ c K T q β p Φ Ψ)
    (he : ∀ᶠ i in atTop, Slices B.d D A M θ (H i) p (charts B U H J K Φ Ψ i)) :
    ScalarSequence B.d D U H L A₀ A M θ T p (charts B U H J K Φ Ψ) H :=
  ⟨fun i => (s.prepared.down.1 i).le,s.prepared.down.2.2,s.prepared.start,s.flat,s.slope,
    (s.strips.and he).mono fun _ hi => hi.1.scalar hi.2,s.scale⟩

end Corner.Turning
