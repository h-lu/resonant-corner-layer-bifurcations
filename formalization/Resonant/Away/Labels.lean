module
public import Resonant.Zoom.Components
public import Resonant.Zoom.Labels
public import Corner.Actual

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}

variable {M : ℕ} {θ : ℝ} {D' : Set (E N)}


abbrev Labels (d : Data N) := {D // Label d D}

def of_components (d : Data N) (s : Set (ConnectedComponents d.surface)) : Labels d := by
  refine ⟨{x | ∃ hx : x ∈ d.surface, ConnectedComponents.mk ⟨x,hx⟩ ∈ s},?_,?_⟩
  · rintro x ⟨hx,_⟩; exact hx
  rintro x ⟨hx,hs⟩ y hy
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z.2,(ConnectedComponents.coe_eq_coe'.mpr hz).symm ▸ hs⟩

lemma of_components_iff (s : Set (ConnectedComponents d.surface)) (x : d.surface) :
    x.val ∈ (of_components d s).val ↔ ConnectedComponents.mk x ∈ s :=
  ⟨fun h => h.choose_spec,fun h => ⟨x.2,h⟩⟩

lemma components_bij (d : Data N) : Function.Bijective (of_components d) := by
  constructor
  · intro s t he
    ext c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← of_components_iff,← of_components_iff,he]
  intro D
  refine ⟨ConnectedComponents.mk '' {x : d.surface | x.val ∈ D.val},Subtype.ext ?_⟩
  ext x
  constructor
  · rintro ⟨hx,y,hy,he⟩
    apply D.2.2 y hy
    rw [connectedComponentIn_eq_image y.2]
    exact ⟨⟨x,hx⟩,ConnectedComponents.coe_eq_coe'.mp he.symm,rfl⟩
  exact fun hx => ⟨D.2.1 hx,⟨x,D.2.1 hx⟩,hx,rfl⟩

lemma labels_card (hd : Geometry d) :
    Nat.card (Labels d) = 2 ^ Nat.card (ConnectedComponents d.surface) := by
  let e := Equiv.ofBijective (of_components d) (components_bij d)
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  let : Finite (ConnectedComponents d.surface) := Finite.of_injective (fun x => e {x})
    (e.injective.comp Set.singleton_injective)
  let := Fintype.ofFinite (ConnectedComponents d.surface)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_set]

def OnePerLabel (d : Data N) (C : ℝ) (M : ℕ) (θ h : ℝ) (D : Set (E N)) :=
  ∃ u, Layer d D C M θ h u ∧ ∀ w, Layer d D C M θ h w → Same d u w

lemma count_layers (hd : Geometry d) (he : ∀ D, Label d D → OnePerLabel d C M θ h D)
    (hr : ∀ u, Member d C M θ h u → ∃! D, Label d D ∧ ProfileSign d D u) :
    AllLabels d C M θ h := by
  refine ⟨he,hr,?_⟩
  choose Y hY hu using (fun D : Labels d => he D D.2)
  let F := fun D => d.closed.domRestrict (Y D)
  have hi : Function.Injective F := by
    intro D D' he
    have hs : Same d (Y D) (Y D') := fun x hx => congrFun he ⟨x,hx⟩
    apply Subtype.ext
    refine Zoom.sign_unique D.2 D'.2 (hY D).2.2 ⟨?_,?_⟩
    · intro x hx
      rw [hs (D'.2.1 hx).1]
      exact (hY D').2.2.1 x hx
    intro x hx
    rw [hs hx.1.1]
    exact (hY D').2.2.2 x hx
  have heq : (fun u : Field N => d.closed.domRestrict u) '' {u | Member d C M θ h u} =
      range F := by
    ext f
    constructor
    · rintro ⟨u,hm,rfl⟩
      obtain ⟨D,⟨hD,hs⟩,_⟩ := hr u hm
      exact ⟨⟨D,hD⟩,funext fun x => hu ⟨D,hD⟩ u ⟨hD,hm,hs⟩ x.2⟩
    rintro ⟨D,rfl⟩
    exact ⟨Y D,(hY D).2.1,rfl⟩
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  rw [heq,(finite_range F).encard_eq_coe,← ncard_def,ncard_range_of_injective hi,labels_card hd]
  norm_cast

end Corner.Away
