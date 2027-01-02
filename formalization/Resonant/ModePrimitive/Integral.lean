module
public import Resonant.ModePrimitive.Carrier

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

def Far (I : Set Meridian.Index) (z : ℤ) (D : ℝ) :=
  ∀ q ∈ I, D ≤ |(q.2:ℝ)-z|

structure Primitive (S : Scale) (I : Set Meridian.Index) (z : ℤ) (f g : Wave) : Prop where
  rapid : rapidWave f
  smooth : rapidWave g
  dx_eq : dx g = f + shift z • g
  support : Meridian.lift S smooth ∈ spanModes S I

variable {S' : Scale}

lemma basis (S : Scale) (hq : q ∈ I) (ha : Far I z D) (hd : 0 < D) :
    ∃ g, Primitive S I z (basisFn S.L q) g := by
  let α := (shift q.2 - shift z)⁻¹
  have hp : shift q.2 - shift z ≠ 0 := norm_pos_iff.mp ((distance q.2 z).symm ▸
    hd.trans_le (ha q hq))
  refine ⟨α • basisFn S.L q,test S.L q,smul_rapid (test S.L q) _,?_,?_⟩
  · rw [Ripple.smul_x (test S.L q),harmonic S q,smul_smul,smul_smul]
    have he : α * shift q.2 = 1 + shift z * α := by
      linear_combination inv_mul_cancel₀ hp
    rw [he,add_smul,one_smul]
  rw [smul S (test S.L q)]
  exact (spanModes S I).smul_mem α (mem_span S hq)

lemma Primitive.add (ha : Primitive S I z f₁ g₁) (hb : Primitive S I z f₂ g₂) :
    Primitive S I z (f₁+f₂) (g₁+g₂) := by
  refine ⟨add_rapid ha.rapid hb.rapid,add_rapid ha.smooth hb.smooth,?_,?_⟩
  · rw [Ripple.add_x ha.smooth hb.smooth,ha.dx_eq,hb.dx_eq,smul_add,add_add_add_comm]
  rw [ModePrimitive.add S ha.smooth hb.smooth]
  exact (spanModes S I).add_mem ha.support hb.support

lemma Primitive.smul (ha : Primitive S I z f g) (α : ℂ) :
    Primitive S I z (α • f) (α • g) := by
  refine ⟨smul_rapid ha.rapid _,smul_rapid ha.smooth _,?_,?_⟩
  · rw [Ripple.smul_x ha.smooth,ha.dx_eq,smul_add,smul_comm α]
  rw [ModePrimitive.smul S ha.smooth]
  exact (spanModes S I).smul_mem _ ha.support

lemma integral (hu : u ∈ spanModes S I) (ha : Far I z D) (hd : 0 < D) :
    ∃ f g, ∃ H : Primitive S I z f g, u = Meridian.lift S H.rapid := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨q,hq,rfl⟩ := hu
    obtain ⟨g,hg⟩ := basis S hq ha hd
    exact ⟨_,_,hg,rfl⟩
  | zero =>
    exact ⟨0,0,⟨zero_rapid,zero_rapid,by rw [x_zero,smul_zero,add_zero],
      by rw [zero S]; exact (spanModes S I).zero_mem⟩,(zero S).symm⟩
  | add u w _ _ hu hw =>
    obtain ⟨_,_,hf,rfl⟩ := hu
    obtain ⟨_,_,hg,rfl⟩ := hw
    exact ⟨_,_,hf.add hg,(add S hf.rapid hg.rapid).symm⟩
  | smul α u _ hu =>
    obtain ⟨_,_,hf,rfl⟩ := hu
    exact ⟨_,_,hf.smul α,(smul S hf.rapid α).symm⟩

end Corner.ModePrimitive
