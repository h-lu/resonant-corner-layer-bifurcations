module
public import Resonant.Orbit.Invariant

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}


def space : Submodule ℂ Wave where
  carrier := {f | rapidWave f}
  add_mem' := fun hf hg => add_rapid hf hg
  zero_mem' := zero_rapid
  smul_mem' := fun c _ hf => smul_rapid hf c

def readL : space →ₗ[ℂ] H where
  toFun f := rep f.val
  map_add' f g := ((read (mem f.property)).add (read (mem g.property))).val.symm
  map_smul' s f := ((read (mem f.property)).smul s).val.symm

def turn (r : Param) : space →ₗ[ℂ] space where
  toFun f := ⟨move r f.val,move_rapid f.property r⟩
  map_add' f g := Subtype.ext (move_add r f.val g.val)
  map_smul' s f := Subtype.ext (move_smul r s f.val)

lemma dense : DenseRange readL := by
  obtain ⟨_,hh⟩ := normalProfiles
  obtain ⟨L,_⟩ := ladder hh.1.1
  have hb : readL.rangeᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply total L
    intro q
    exact (Submodule.mem_orthogonal _ _).mp hu (vector L q) ⟨⟨_,test L q⟩,rfl⟩
  have he : readL.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,hb]
    simp
  intro u
  change u ∈ closure (readL.range : Set H)
  rw [← Submodule.topologicalClosure_coe,he]
  exact Submodule.mem_top

lemma turn_norm (r : Param) (f : space) : ‖(readL.comp (turn r)) f‖ = ‖readL f‖ :=
  norm_move f.property r

def action (r : Param) : H →ₗᵢ[ℂ] H :=
  (readL.comp (turn r)).extendOfIsometry dense (turn_norm r)

lemma act (hf : rapidWave f) (r : Param) : action r (rep f) = rep (move r f) :=
  (readL.comp (turn r)).extendOfIsometry_eq dense (turn_norm r) ⟨f,hf⟩

lemma action_rep (hf : rapidWave f) (r : Param) : Rep (action r (rep f)) (move r f) := by
  rw [act hf]
  exact read (mem (move_rapid hf r))

lemma induction {P : H → Prop} (hc : IsClosed {x | P x}) (hp : ∀ f, rapidWave f → P (rep f)) :
    ∀ y, P y := by
  refine dense.induction ?_ hc
  rintro _ ⟨f,rfl⟩
  exact hp _ f.property

@[simp] lemma action_zero (y : H) : action 0 y = y := by
  refine induction (P := fun x => action 0 x = x) (isClosed_eq (action 0).continuous continuous_id)
    (fun f hf => ?_) y
  rw [act hf,move_zero]

lemma compose (r q : Param) (y : H) :
    action r (action q y) = phase (q.2*r.1.1) • action (r+q) y := by
  refine induction (P := fun y => action r (action q y) = phase (q.2*r.1.1) • action (r+q) y)
    (isClosed_eq ((action r).continuous.comp (action q).continuous)
      (by fun_prop)) (fun f hf => ?_) y
  rw [act hf,act (move_rapid hf _),act hf,move_move]
  exact ((read (mem (move_rapid hf _))).smul _).val.symm


end Corner.Orbit
