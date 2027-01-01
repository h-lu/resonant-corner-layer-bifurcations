module
public import Resonant.Smooth.GradAlgebra

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}
variable {A B' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {I : Opens ℝ} {t : ℝ} {u v : ℝ → X P}


variable {L : A →L[ℝ] X P}

def step (L : A →L[ℝ] X P) : Submodule ℝ (X P × (Fin N → A)) where
  carrier := {p | Grad p.1 (fun i => L (p.2 i))}
  zero_mem' := by simpa using Grad.zero P
  add_mem' := by
    intro a b ha hb
    change Grad a.1 (fun i => L (a.2 i)) at ha
    change Grad b.1 (fun i => L (b.2 i)) at hb
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    exact ha.add hb
  smul_mem' := by
    intro c a ha
    change Grad a.1 (fun i => L (a.2 i)) at ha
    simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul]
    exact ha.smul c

lemma step_closed (L : A →L[ℝ] X P) :
    IsClosed (step L : Set (X P × (Fin N → A))) := by
  apply IsSeqClosed.isClosed
  intro W b hW hb
  refine Grad.limit (A := fun j i => L ((W j).2 i)) (Z := fun j => (W j).1) (fun j => hW j) hb.fst_nhds ?_
  exact tendsto_pi_nhds.mpr fun i => (L.continuous.tendsto _).comp
    ((tendsto_pi_nhds.mp hb.snd_nhds) i)

instance stepNorm (L : A →L[ℝ] X P) : NormedSpace ℝ (step L) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := X P × (Fin N → A)) (step L)

instance stepComplete [CompleteSpace A] (L : A →L[ℝ] X P) : CompleteSpace (step L) :=
  (step_closed L).completeSpace_coe

def fstL (L : A →L[ℝ] X P) : step L →L[ℝ] X P :=
  (ContinuousLinearMap.fst ℝ _ _).comp (step L).subtypeL

lemma fstL_inj (h : Function.Injective L) : Function.Injective (fstL L) := by
  intro a b hab
  have h₁ : Grad a.val.1 (fun i => L (a.val.2 i)) := a.property
  have h₂ : Grad b.val.1 (fun i => L (b.val.2 i)) := b.property
  have he : a.val.1 = b.val.1 := hab
  rw [he] at h₁
  exact Subtype.ext (Prod.ext he (funext fun i => h (congrFun (h₁.unique h₂) i)))

def Curve (I : Opens ℝ) (P : Base N) : ℕ → (ℝ → X P) → Prop
  | 0, u => ContDiffOn ℝ ∞ u (I : Set ℝ)
  | k+1, u => ContDiffOn ℝ ∞ u (I : Set ℝ) ∧
    ∃ p : Fin N → ℝ → X P, (∀ t ∈ I, Grad (u t) (fun i => p i t)) ∧ ∀ i, Curve I P k (p i)

structure Models (P : Base N) (n : ℕ) (L : A →L[ℝ] X P) : Prop where
  inj : Function.Injective L
  range : ∀ z, Regular P n z ↔ ∃ a, L a = z
  curves : ∀ (I : Opens ℝ) u, Curve I P n u ↔
    ∃ w, ContDiffOn ℝ ∞ w (I : Set ℝ) ∧ ∀ t ∈ I, L (w t) = u t

lemma smoothPost (T : A →L[ℝ] B') {u : ℝ → A}
    (h : ContDiffOn ℝ ∞ u (I : Set ℝ)) : ContDiffOn ℝ ∞ (fun t => T (u t)) (I : Set ℝ) :=
  T.contDiff.comp_contDiffOn h

lemma Models.next (h : Models P n L) : Models (A := ↥(step L)) P (n+1) (fstL L) := by
  classical
  refine ⟨fstL_inj h.inj,fun z => ⟨?_,?_⟩,fun I u => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hq⟩
    choose a ha using fun i => (h.range _).mp (hq i)
    exact ⟨⟨(z,a),show Grad z (fun i => L (a i)) by simpa only [ha]⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨fun i => L (a.val.2 i),a.property,fun i => (h.range _).mpr ⟨_,rfl⟩⟩
  · rintro ⟨hu,p,hp,hq⟩
    choose w hw he using fun i => (h.curves I _).mp (hq i)
    let W : ℝ → X P × (Fin N → A) := fun t => (u t,fun i => w i t)
    have hs : ContDiffOn ℝ ∞ W (I : Set ℝ) := hu.prodMk (contDiffOn_pi.mpr hw)
    have hm (t) (ht : t ∈ I) : W t ∈ step L := by
      change Grad (u t) (fun i => L (w i t))
      rw [show (fun i => L (w i t)) = fun i => p i t from funext fun i => he i t ht]
      exact hp t ht
    let G : ℝ → step L := fun t => if ht : t ∈ I then ⟨_,hm t ht⟩ else 0
    have he' (t) (ht : t ∈ I) : (G t).val = W t := by simp [G,ht]
    refine ⟨G,sub_smooth (step_closed L) G (hs.congr (fun _ ht => he' _ ht)),fun t ht => ?_⟩
    exact congrArg Prod.fst (he' _ ht)
  · rintro ⟨w,hw,he⟩
    let p := fun i t => L ((w t).val.2 i)
    have h₁ : ContDiffOn ℝ ∞ (fun t => (w t).val) (I : Set ℝ) :=
      smoothPost (A := ↥(step L)) (B' := X P × (Fin N → A)) (step L).subtypeL hw
    have h₂ : ContDiffOn ℝ ∞ (fun t => fstL L (w t)) (I : Set ℝ) :=
      smoothPost (A := ↥(step L)) (B' := X P) (fstL L) hw
    refine ⟨h₂.congr (fun _ ht => (he _ ht).symm),
      p,fun t ht => ?_,fun i => (h.curves I (p i)).mpr
        ⟨fun t => (w t).val.2 i,contDiffOn_pi.mp h₁.snd i,fun _ _ => rfl⟩⟩
    rw [← he _ ht]
    exact (w t).property

end Corner.Up
