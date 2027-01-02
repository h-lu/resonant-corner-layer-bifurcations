module
public import Resonant.ShapeOrder.Gate

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

def degree (i : Axis) := if i = 2 then 1 else 0
def order (i j : Axis) (n : ℕ) := n + (degree i + degree j)

def weighted (i j : Axis) : Family := fun q _ => FlatForm.wt q.2 i * FlatForm.wt q.2 j

lemma weight_size (h : ℝ) (i : Axis) : FlatForm.wt h i = h^degree i := by
  fin_cases i <;> simp [FlatForm.wt,degree]

lemma slot_scale (i j : Axis) (h C : ℝ) (n : ℕ) :
    C * h ^ order i j n = GroundForm.scale h (C*h^n) i j := by
  rw [order,GroundForm.scale,weight_size,weight_size,pow_add,pow_add]
  ring

lemma rated_slots (K : Set ℝ) (κ : Bool) (i j : Axis) :
    Rated K κ (degree i + degree j) (weighted i j) := by
  have ht (i : Axis) : Rated K κ (degree i) (fun q _ => FlatForm.wt q.2 i) := by
    have he := (rated_step K κ).power (degree i)
    rw [one_mul] at he
    exact he.eq fun q p => by simp only [Pi.pow_apply,step,weight_size]
  exact (ht i).mul (ht j)

def signed (i j : Axis) (F : Family) := F + const (parity i * parity j) * reverse F

structure Strong (K : Set ℝ) (i j : Axis) (F : Family) : Prop where
  first : Rated K false (order i j 1) F
  pure : (i = 2 ↔ j = 2) → Rated K false (order i j 2) (signed i j F)
  mixed : ¬ (i = 2 ↔ j = 2) → Rated K true (order i j 1) F

lemma Agree.signed (he : Agree K F G) (i j : Axis) :
    Agree K (ShapeOrder.signed i j F) (ShapeOrder.signed i j G) := by
  filter_upwards [he,(mirror K).eventually he] with y ha hb
  filter_upwards [ha,hb] with q ha hb
  simp only [ShapeOrder.signed,Pi.add_apply,Pi.mul_apply,reverse,ha,hb]

lemma Strong.congr (hf : Strong K i j F) (he : Agree K F G) : Strong K i j G :=
  ⟨hf.first.congr he,fun h => (hf.pure h).congr (he.signed _ _),fun h => (hf.mixed h).congr he⟩

lemma Strong.swap (hf : Strong K i j F) : Strong K j i F := by
  have he : order j i = order i j := by unfold order; rw [Nat.add_comm (degree j)]
  constructor
  · rw [he]; exact hf.first
  · intro ht
    rw [he,signed,mul_comm (parity j)]
    exact hf.pure ht.symm
  intro ht
  rw [he]
  exact hf.mixed (fun h => ht h.symm)

lemma pure_slot (hf : TorusFamily P) (hk : K ⊆ P.I) (hij : i = 2 ↔ j = 2)
    (he : Pure K (parity i * parity j) F) :
    Strong K i j (F * gate * weighted i j) := by
  have hx := he.mul_even (rated_gate hf hk false) even_gate
  have hw := rated_slots K false i j
  refine ⟨hx.first.mul hw,fun _ => (hx.cancel.mul hw).eq ?_,fun h => False.elim (h hij)⟩
  intro q p
  simp only [signed,Pi.add_apply,Pi.mul_apply,reverse,weighted]
  ring

lemma mixed_slot (hf : TorusFamily P) (hk : K ⊆ P.I) (hij : ¬ (i = 2 ↔ j = 2))
    (he : Rated K true 1 F) : Strong K i j (F * gate * weighted i j) := by
  have hx := (he.mul (rated_gate hf hk true)).mul (rated_slots K true i j)
  exact ⟨hx.bare,fun h => False.elim (hij h),fun _ => hx⟩

end Corner.ShapeOrder
