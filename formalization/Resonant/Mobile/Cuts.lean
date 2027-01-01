module
public import Resonant.Mobile.Core

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

lemma near_label (hd : Geometry d) (hD : Label d D) (hy : y ∈ D)
    (hr : r < d.r₀) (hx : dist x y < r) : x ∈ band d D r := by
  obtain ⟨T⟩ := collar hd
  let S := ball y T.R
  have h₀ := hD.1 hy
  have ht (z) (hz : z ∈ S) := T.local_info z
    ((infDist_le_dist_of_mem h₀).trans_lt (mem_ball.mp hz))
  have hc : ContinuousOn T.π S := fun z hz => (ht _ hz).2.2.1.continuousAt.continuousWithinAt
  have hm : T.π '' S ⊆ d.surface := image_subset_iff.mpr fun z hz => (ht _ hz).2.2.2.1
  have ha : y ∈ T.π '' S := ⟨y,mem_ball_self (T.pos hd),(T.base hd h₀).2⟩
  have hs := ((convex_ball y T.R).isPreconnected.image T.π hc).subset_connectedComponentIn ha hm
  have hi : x ∈ S := mem_ball.mpr (hx.trans (hr.trans T.radius))
  obtain ⟨_,_,_,_,he,hρ,_⟩ := ht x hi
  exact ⟨_,hD.2 _ hy (hs (mem_image_of_mem _ hi)),_,abs_lt.mp
    (hρ.trans_lt ((infDist_le_dist_of_mem h₀).trans_lt hx)),he⟩

lemma near_strip (hd : Geometry d) (hD : Label d D) (hx : x ∈ strip d D a)
    (hb : b < d.r₀) (hz : dist z x + a < b) : z ∈ band d D b := by
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  exact near_label hd hD hy hb ((dist_triangle ..).trans_lt ((add_le_add le_rfl
    ((tube_distance hd (hD.1 hy) t).trans_le (abs_le.mpr ht))).trans_lt hz))

lemma common_cut (he : CommonLowerJets d e D) (hf : SliceCut d D a b f)
    (hb : b < e.r₀) : SliceCut e D a b f := by
  refine ⟨hf.start,hf.lt,hb,hf.reg,?_,?_,hf.bounds⟩
  · rw [strip,← common_tube he.2.2.2.1]; exact hf.on
  rw [strip,← common_tube he.2.2.2.1]; exact hf.supp

lemma finite_cuts (hs : SmoothCompactData S) (ha : 0 < a) (hab : a < b) :
    ∃ F : Set (Field N), F.Finite ∧ (∀ f ∈ F, ContDiff ℝ ∞ f) ∧
      ∀ d ∈ S, b < d.r₀ → ∀ D, Label d D → ∃ f ∈ F, SliceCut d D a b f := by
  obtain ⟨C,hC,h⟩ := size hs
  let t := (b-a)/3
  have ht : 0 < t := by unfold t; linarith
  have hi : a+t < b-t := by unfold t; linarith
  have hp : closedBall (0:E N) C ⊆ ⋃ y, ball y t := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_ball_self ht⟩
  obtain ⟨I,hI⟩ := (isCompact_closedBall (0:E N) C).elim_finite_subcover
    (fun y => ball y t) (fun _ => isOpen_ball) hp
  let K := fun J : Finset (E N) => ⋃ y ∈ J, closedBall y (a+t)
  let O := fun J : Finset (E N) => ⋃ y ∈ J, ball y (b-t)
  have hco (J) : IsClosed (K J) := isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hop (J) : IsOpen (O J) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hko (J) : K J ⊆ O J := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y,hy,closedBall_subset_ball hi hx⟩
  choose f hf he ho hk using fun J => exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (hop J) (hco J) (hko J)
  refine ⟨f '' (I.powerset : Set (Finset (E N))),I.powerset.finite_toSet.image f,
    forall_mem_image.mpr fun J _ => hf J,fun d hd hb D hD => ?_⟩
  let J := I.filter fun z => ∃ y ∈ D, dist y z < t
  have hg := hs.1 _ hd
  refine ⟨f J,mem_image_of_mem _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)),
    ha,hab,hb,hf J,?_,?_,fun x => he J (mem_range_self x)⟩
  · rintro _ ⟨y,hy,r,hr,rfl⟩
    have hy' : y ∈ closedBall (0:E N) C := by
      rw [mem_closedBall,dist_zero_right]; exact h _ hd _ (hD.1 hy).1
    obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hI hy')
    apply (hk J _).mp
    exact mem_iUnion₂.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,y,hy,hzy⟩,mem_closedBall.mpr
      ((dist_triangle _ y _).trans (add_le_add
        ((tube_distance hg (hD.1 hy) r).trans_le (abs_le.mpr hr)) (mem_ball.mp hzy).le))⟩
  rw [tsupport,ho]
  apply closure_minimal _ (strip_compact hg hD b).isClosed
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
  obtain ⟨y,hy,hyz⟩ := (Finset.mem_filter.mp hz).2
  exact band_sub le_rfl (near_label hg hD hy hb (by
    linarith [mem_ball.mp hxz,dist_triangle_right x y z]))


end Corner.Mobile
