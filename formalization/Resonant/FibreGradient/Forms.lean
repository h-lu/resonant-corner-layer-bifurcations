module
public import Resonant.FibreEnergy.Uniform

@[expose] public noncomputable section
namespace Corner.FibreGradient
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}
open FibreEnergy
open BallZero (Fourth)


def mixed (β : Weight B) (u w : X B) := β.square * (u*w)

lemma mixed_mem (hβ : β.vec ∈ G.fixed) (hu : u ∈ G.fixed) (hw : w ∈ G.fixed) :
    mixed β u w ∈ G.fixed := G.mul (G.sq hβ) (G.mul hu hw)

lemma mix_comm (β : Weight B) (u w : X B) : mixed β u w = mixed β w u := by
  rw [mixed,mixed,mul_comm u w]

lemma diagonal (β : Weight B) (w : X B) : mixed β w w = FibreEnergy.source β w := by
  rw [mixed,FibreEnergy.source,sq]

lemma mix_add (β : Weight B) (u v w : X B) :
    mixed β (u+v) w = mixed β u w + mixed β v w := by simp only [mixed,add_mul,mul_add]

lemma mix_smul (β : Weight B) (s : ℝ) (u w : X B) :
    mixed β (s • u) w = s • mixed β u w := by simp only [mixed,smul_mul_assoc,mul_smul_comm]

lemma mix_adjoint (β : Weight B) (u v w : X B) :
    β.mass (mixed β u v) w = β.mass u (mixed β v w) := by
  rw [β.comm u,mixed,mixed,β.mass_sq,β.mass_sq,mul_comm u v,Folds.pair_mul,Folds.pair_comm]

lemma represent {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E n → E n → Y) (hs : ∀ x y, f x y = f y x)
    (ha : ∀ x y z, f (x+y) z = f x z + f y z) (hm : ∀ (t : ℝ) x y, f (t • x) y = t • f x y) :
    ∃ Q : E n →L[ℝ] E n →L[ℝ] Y, ∀ x y, Q x y = f x y := by
  let L := LinearMap.mk₂ ℝ f ha hm (fun x y z => by rw [hs,ha,hs y,hs z])
    (fun t x y => by rw [hs,hm,hs y])
  exact ⟨LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L),fun x y => rfl⟩

lemma forms (H : FibreInverse.DataAt G β u T) (D : Solver G) :
    ∃ Q V : E n →L[ℝ] E n →L[ℝ] X B,
      (∀ x y, Q x y = mixed β (T x) (T y)) ∧
      (∀ x y, V x y = solve G D (mixed β (T x) (T y))) := by
  have h (x y : E n) := mixed_mem H.weight (H.range x) (H.range y)
  obtain ⟨Q,hQ⟩ := represent (fun x y => mixed β (T x) (T y))
    (fun _ _ => mix_comm ..) (fun _ _ _ => by rw [map_add,mix_add])
    (fun _ _ _ => by rw [map_smul,mix_smul])
  obtain ⟨V,hV⟩ := represent (fun x y => solve G D (mixed β (T x) (T y)))
    (fun _ _ => by rw [mix_comm]) (fun x y z => by rw [map_add,mix_add,solve_add D (h x z) (h y z)])
    (fun t x y => by rw [map_smul,mix_smul,solve_smul D (h x y)])
  exact ⟨Q,V,hQ,hV⟩

end Corner.FibreGradient
