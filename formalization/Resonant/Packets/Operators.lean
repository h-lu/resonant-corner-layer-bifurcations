module
public import Resonant.Packets.Distance

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

lemma reflect_inner (u w : graph S.A) :
    ⟪reflect S u,reflect S w⟫_ℂ = conj ⟪u,w⟫_ℂ := by
  have h {y y₁ z z₁ : H} {f g : Wave}
      (hf : Rep y f) (hg : Rep z g) (hf' : Rep y₁ (star f)) (hg' : Rep z₁ (star g)) :
      ⟪y₁,z₁⟫_ℂ = conj ⟪y,z⟫_ℂ := by
    rw [hf'.scalar hg',hf.scalar hg,bracket_star,map_mul,Complex.conj_ofReal]
  have hw (u : graph S.A) :
      Rep (B S.A (reflect S u)) (star (times S.A (jet u).val)) := by
    refine (reflect_rep (S := S) (realizes u)).weight.congr ?_
    filter_upwards with p
    simp only [Function.uncurry,times,conjJet,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_ofReal]
  have hu := reflect_rep (S := S) (realizes u)
  have hv := reflect_rep (S := S) (realizes w)
  rw [graph_inner,graph_inner]
  simp only [map_add]
  rw [h (realizes u).val (realizes w).val hu.val hv.val,
      h (realizes u).z (realizes w).z hu.z hv.z,
      h (realizes u).x (realizes w).x hu.x hv.x,
      h (realizes u).weight (realizes w).weight (hw u) (hw w)]

lemma reflect_eq {u w : graph S.A}
    (h : ∀ y, ⟪reflect S y,w⟫_ℂ = conj ⟪y,u⟫_ℂ) : w = reflect S u := by
  apply ext_inner_left ℂ
  intro y
  exact (by rw [← reflect_twice y,h,reflect_inner])

lemma base_pair (u w : graph S.A) : ⟪u,base S w⟫_ℂ = ⟪J S.A u,J S.A w⟫_ℂ :=
  dual_pair _ _

lemma reflect_base (u : graph S.A) : base S (reflect S u) = reflect S (base S u) := by
  apply reflect_eq
  intro w
  rw [base_pair,base_pair,(reflect_rep (S := S) (realizes w)).val.scalar
    (reflect_rep (S := S) (realizes u)).val,(realizes w).val.scalar (realizes u).val,
    map_mul,Complex.conj_ofReal,conjJet,conjJet,bracket_star]

def metric (S : Scale) (ξ : Coeff S r) : Coeff S r := fun i m => base S (ξ i m)
def coeffScale (a : ℝ) (ξ : Coeff S r) : Coeff S r := (a:ℂ) • ξ

lemma RealCoeff.metric (hξ : RealCoeff M ξ) : RealCoeff M (Packets.metric S ξ) := by
  intro i m
  refine ⟨?_,fun hp hm => ?_⟩
  · simp only [Packets.metric,(hξ i m).1,reflect_base]
  · simp only [Packets.metric,(hξ i m).2 hp hm,map_zero]

lemma RealCoeff.scale (hξ : RealCoeff M ξ) (a : ℝ) : RealCoeff M (coeffScale a ξ) := by
  intro i m
  refine ⟨?_,fun hp hm => ?_⟩
  · simp only [coeffScale,Pi.smul_apply,(hξ i m).1,reflect_scale]
  · simp only [coeffScale,Pi.smul_apply,(hξ i m).2 hp hm,smul_zero]

namespace System

variable (P : System v M h)

lemma mode_reflect (i : Fin r) (m : ℤ) (u : graph P.S.A) :
    (P.mode i (-m)).T (reflect P.S u) = reflect P.S ((P.mode i m).T u) := by
  apply reflect_eq
  intro w
  rw [← P.form i (-m) (reflect_rep (S := P.S) (realizes w)) (reflect_rep (S := P.S) (realizes u)),
    ← P.form i m (realizes w) (realizes u),form_star,Int.natAbs_neg,map_mul,Complex.conj_ofReal]

def operate (ξ : Coeff P.S r) : Coeff P.S r := fun i m => (P.mode i m).T (ξ i m)

lemma real_operate {ξ : Coeff P.S r} (hr : RealCoeff M ξ) : RealCoeff M (P.operate ξ) := by
  intro i m
  refine ⟨?_,fun hp hm => ?_⟩
  · simp only [operate,(hr i m).1,P.mode_reflect]
  · simp only [operate,(hr i m).2 hp hm,map_zero]

def Eigen (a : ℝ) (ξ : Coeff P.S r) := P.operate ξ = coeffScale a (metric P.S ξ)

lemma eigen_iff {ξ : Coeff P.S r} : P.Eigen a ξ ↔ ∀ i m, (P.mode i m).Eigen a (ξ i m) :=
  ⟨fun he i m => congrFun (congrFun he i) m,fun he => funext fun i => funext fun m => he i m⟩

end System


end Corner.Packets
