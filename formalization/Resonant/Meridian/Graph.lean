module
public import Resonant.Meridian.Weight

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}


abbrev Quad := PiLp 2 (fun _ : Fin 4 => H)

def proj (i : Fin 4) : Quad →L[ℂ] H := PiLp.proj 2 _ i

def weak (f : Wave) (i : Fin 4) (g : Wave) : Quad →L[ℂ] ℂ :=
  (innerSL ℂ (rep g)).comp (proj 0) + (innerSL ℂ (rep f)).comp (proj i)

def graph (A : Weight) : Submodule ℂ Quad where
  carrier := {u | linked A (proj 0 u) (proj 3 u) ∧ ∀ f, rapidWave f →
    weak f 1 (dz f) u = 0 ∧ weak f 2 (dx f) u = 0}
  add_mem' := by
    rintro u w ⟨hu,hu'⟩ ⟨hw,hw'⟩
    refine ⟨by rw [map_add,map_add]; exact hu.add hw,fun f hf => ?_⟩
    rw [map_add,map_add,(hu' f hf).1,(hu' f hf).2,(hw' f hf).1,(hw' f hf).2,add_zero]
    exact ⟨rfl,rfl⟩
  zero_mem' := ⟨by rw [map_zero,map_zero]; exact linked.zero A,fun _ _ => ⟨map_zero _,map_zero _⟩⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    refine ⟨by rw [map_smul,map_smul]; exact hu.smul c,fun f hf => ?_⟩
    rw [map_smul,map_smul,(hu' f hf).1,(hu' f hf).2,smul_zero]
    exact ⟨rfl,rfl⟩

lemma closed (A : Weight) : IsClosed (graph A : Set Quad) := by
  apply IsSeqClosed.isClosed
  intro u w hu ht
  refine ⟨linked.limit (fun i => (hu i).1) (((proj 0).continuous.tendsto w).comp ht)
    (((proj 3).continuous.tendsto w).comp ht),fun f hf => ?_⟩
  exact ⟨tendsto_nhds_unique (((weak f 1 (dz f)).continuous.tendsto w).comp ht)
    (tendsto_const_nhds.congr (fun i => ((hu i).2 f hf).1.symm)),
    tendsto_nhds_unique (((weak f 2 (dx f)).continuous.tendsto w).comp ht)
    (tendsto_const_nhds.congr (fun i => ((hu i).2 f hf).2.symm))⟩

instance complete (A : Weight) : CompleteSpace (graph A) := (closed A).completeSpace_coe

def J (A : Weight) : graph A →L[ℂ] H := (proj 0).comp (graph A).subtypeL
def Z (A : Weight) : graph A →L[ℂ] H := (proj 1).comp (graph A).subtypeL
def X (A : Weight) : graph A →L[ℂ] H := (proj 2).comp (graph A).subtypeL
def B (A : Weight) : graph A →L[ℂ] H := (proj 3).comp (graph A).subtypeL

variable {a₀ b₀ : graph A}

lemma link_graph (u : graph A) : linked A (J A u) (B A u) := u.property.1

lemma weak_graph (u : graph A) (hf : rapidWave f) :
    ⟪rep (dz f),J A u⟫_ℂ + ⟪rep f,Z A u⟫_ℂ = 0 ∧
    ⟪rep (dx f),J A u⟫_ℂ + ⟪rep f,X A u⟫_ℂ = 0 :=
  u.property.2 f hf

lemma graph_inner (u v : graph A) :
    ⟪u,v⟫_ℂ = ⟪J A u,J A v⟫_ℂ + ⟪Z A u,Z A v⟫_ℂ + ⟪X A u,X A v⟫_ℂ + ⟪B A u,B A v⟫_ℂ := by
  change ⟪u.val,v.val⟫_ℂ = _
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  rfl

lemma graph_norm (u : graph A) :
    ‖u‖^2 = ‖J A u‖^2 + ‖Z A u‖^2 + ‖X A u‖^2 + ‖B A u‖^2 := by
  change ‖u.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four]
  rfl



lemma J_injective (L : Ladder) (A : Weight) : Function.Injective (J A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hw (q : Index) := weak_graph u (test L q)
  simp only [hu,inner_zero_right,zero_add] at hw
  have hz : Z A u = 0 := total L (fun q => (hw q).1)
  have hx : X A u = 0 := total L (fun q => (hw q).2)
  have hb : B A u = 0 := by
    have h := link_graph u
    rw [hu] at h
    exact (h.rep Rep.zero).eq (by rw [times_zero]; exact Rep.zero)
  have hn := graph_norm u
  simpa [hu,hz,hx,hb] using hn

lemma graph_bounds (u : graph A) : ‖J A u‖ ≤ ‖u‖ ∧ ‖Z A u‖ ≤ ‖u‖ ∧ ‖X A u‖ ≤ ‖u‖ ∧
    ‖B A u‖ ≤ ‖u‖ := by
  have h := graph_norm u
  have h₁ := sq_nonneg ‖J A u‖
  have h₂ := sq_nonneg ‖Z A u‖
  have h₃ := sq_nonneg ‖X A u‖
  have h₄ := sq_nonneg ‖B A u‖
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;> linarith


end Corner.Meridian
