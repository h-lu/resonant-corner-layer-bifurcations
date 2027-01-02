module
public import Resonant.SlowWindow.Result

@[expose] public noncomputable section
namespace Corner.ModeCut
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

def spanModes (S : Scale) (I : Set Meridian.Index) :=
  Submodule.span ℂ (mode S '' I)

abbrev band (S : Scale) (I : Set Meridian.Index) :=
  (spanModes S I).topologicalClosure

def keep (I : Set Meridian.Index) (u : graph S.A) : graph S.A :=
  (band S I).starProjection u

def coeff (u : graph S.A) (q : Meridian.Index) :=
  ⟪vector S.L q,J S.A u⟫_ℂ

lemma mem_span (S : Scale) (hp : p ∈ I) : mode S p ∈ spanModes S I :=
  Submodule.subset_span ⟨_,hp,rfl⟩

lemma span_le (S : Scale) (I : Set Meridian.Index) : spanModes S I ≤ band S I :=
  Submodule.le_topologicalClosure _

lemma extend (hu : u ∈ band S I) {P : graph S.A → Prop}
    (hc : IsClosed {u | P u}) (hp : ∀ u ∈ spanModes S I, P u) : P u :=
  closure_minimal (show (spanModes S I : Set (graph S.A)) ⊆ {u | P u}
    from fun u hu => hp u hu) hc hu

lemma off_span (hu : u ∈ spanModes S I) (hq : q ∉ I) : coeff u q = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p,hp,rfl⟩ := hu
    rw [coeff,J_mode,vector_inner,ite_eq_right (show q ≠ p from fun he => hq (he.symm ▸ hp))]
  | zero => rw [coeff,map_zero,inner_zero_right]
  | add u v _ _ h k => rw [coeff,map_add,inner_add_right]; unfold coeff at h k; rw [h,k,add_zero]
  | smul a u _ h => rw [coeff,map_smul,inner_smul_right,show ⟪_,_⟫_ℂ = 0 from h,mul_zero]

lemma off (hu : u ∈ band S I) (hq : q ∉ I) : coeff u q = 0 :=
  extend hu (P := fun y => coeff y q = 0)
    (isClosed_eq (by unfold coeff; fun_prop) continuous_const) (fun _ hy => off_span hy hq)

lemma mem (I : Set Meridian.Index) (u : graph S.A) : keep I u ∈ band S I :=
  (band S I).starProjection_apply_mem u

lemma on_band (u : graph S.A) (hq : q ∈ I) : coeff (keep I u) q = coeff u q := by
  have he := (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := band S I) u) _
    (span_le S I (mem_span S hq))
  rw [Meridian.diagonal,map_sub,inner_sub_right] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (level_ge S q)).ne'))).symm

lemma filter_coeff (I : Set Meridian.Index) (u : graph S.A) (q : Meridian.Index) :
    coeff (keep I u) q = if q ∈ I then coeff u q else 0 := by
  by_cases hq : q ∈ I
  · rw [ite_eq_left hq,on_band u hq]
  rw [ite_eq_right hq,off (mem I u) hq]

lemma ext (he : ∀ q, coeff u q = coeff w q) : u = w := by
  apply sub_eq_zero.mp
  apply mode_total S
  intro q
  rw [Meridian.diagonal,map_sub,inner_sub_right,show ⟪vector S.L q,J S.A u⟫_ℂ = ⟪vector S.L q,J S.A w⟫_ℂ from he q,sub_self,mul_zero]

lemma of_off (hu : ∀ q, q ∉ I → coeff u q = 0) : u ∈ band S I := by
  have he : u = keep I u := by
    apply ext
    intro q
    rw [filter_coeff]
    split
    · rfl
    exact hu q ‹_›
  rw [he]
  exact mem _ _

end Corner.ModeCut
