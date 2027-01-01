module
public import Resonant.PacketMaps.Product

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def Equation (P : Packets.System v M h) (e : Fin k → Packet r) (F Y : V M) :=
  MPerp e Y ∧ ∀ w : V M, MPerp e w → form P w Y = pairing P.S M w F

lemma existsUnique (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hc : CoversNull v M h A) (F : V M) : ∃! Y, Equation P e F Y := by
  have hr := real F
  obtain ⟨u,hu,he⟩ := P.solve_projected hF hc (project_real hF.2.1 hr) (project_perp hF hr P.S)
  let Y : V M := ⟨Packets.project e u,project_real hF.2.1 hu⟩
  have hY : Equation P e F Y := ⟨project_perp hF hu P.S,fun w hw =>
    P.solved hF hr hu he (embedded (real w)) hw⟩
  refine ⟨Y,hY,fun Z hZ => ?_⟩
  have hw (W : V M) (hW : Equation P e F W) : Weak v M h e F (packetJet W) :=
    ⟨embedded (real W),hW.1,fun w hr ht => hW.2 ⟨w,hr⟩ ht⟩
  exact Subtype.ext (field_injective (real Z) (real Y) P.S
    ((same_packet (embedded (real Z)) (embedded (real Y)) P.S).mp
      (P.weak_unique hF hc hr (hw Z hZ) (hw Y hY))))

lemma perp_iff (S : Scale) (he : ∀ j, RealPacket M (e j)) (Y : V M) :
    MPerp e Y ↔ ∀ j, pairing S M (⟨e j,he j⟩ : V M) Y = 0 := Iff.rfl

def inverse (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hc : CoversNull v M h A) : V M →ₗ[ℝ] V M where
  toFun F := (existsUnique P hF hc F).choose
  map_add' F G := by
    have h₁ := (existsUnique P hF hc F).choose_spec.1
    have h₂ := (existsUnique P hF hc G).choose_spec.1
    symm
    apply (existsUnique P hF hc _).choose_spec.2
    refine ⟨(perp_iff P.S hF.2.1 _).mpr (fun i => ?_),fun w hw => ?_⟩
    · rw [map_add,(perp_iff P.S hF.2.1 _).mp h₁.1 i,(perp_iff P.S hF.2.1 _).mp h₂.1 i,add_zero]
    · rw [map_add,map_add,h₁.2 w hw,h₂.2 w hw]
  map_smul' a F := by
    have h₁ := (existsUnique P hF hc F).choose_spec.1
    symm
    apply (existsUnique P hF hc _).choose_spec.2
    refine ⟨(perp_iff P.S hF.2.1 _).mpr (fun i => ?_),fun w hw => ?_⟩
    · rw [RingHom.id_apply,map_smul,(perp_iff P.S hF.2.1 _).mp h₁.1 i,smul_zero]
    · rw [RingHom.id_apply,map_smul,map_smul,h₁.2 w hw]

lemma solution (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hc : CoversNull v M h A) (x : E k) :
    let u := frame hF.2.1 x
    ModelInverseSquare v M h e x (inverse P hF hc (product P u u)) := by
  intro u
  have ht := (existsUnique P hF hc (product P u u)).choose_spec.1
  exact ⟨real _,ht.1,fun w hw ho => ht.2 ⟨w,hw⟩ ho⟩

end Corner.PacketMaps
