module
public import Resonant.Elliptic.Commute
public import TauCeti.Analysis.Normed.Operator.Holder

/-! Local Holder data for the differentiated equation. -/
@[expose] public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}
variable {e : E N} {D : E N → Form N} {w : W O}

namespace LocHalf
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  {f g : E N → X} {F : E N → Y}

lemma of_lip {L : ℝ≥0} (h : LipschitzOnWith L f (O : Set (E N))) : LocHalf O f := by
  intro x hx
  exact ⟨(O : Set (E N)) ∩ ball x (1/2),inter_mem (O.isOpen.mem_nhds hx)
    (ball_mem_nhds x (by norm_num)),half_of_lip (h.mono inter_subset_left) inter_subset_right⟩

lemma map {p : X → Y} {L : ℝ≥0} (hf : LocHalf O f) (hp : LipschitzWith L p) :
    LocHalf O (fun x => p (f x)) := by
  intro x hx
  obtain ⟨T,hT,K,hK⟩ := hf x hx
  have hh := hp.holderWith.comp_holderOnWith hK
  rw [one_mul] at hh
  exact ⟨T,hT,_,hh⟩

lemma sub (hf : LocHalf O f) (hg : LocHalf O g) : LocHalf O (fun x => f x - g x) := by
  intro x hx
  obtain ⟨T,hT,_,hK⟩ := hf x hx
  obtain ⟨S,hS,_,hL⟩ := hg x hx
  exact ⟨T ∩ S,inter_mem hT hS,_,(hK.mono inter_subset_left).sub (hL.mono inter_subset_right)⟩

lemma bilinear [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    (hf : LocHalf O f) (hF : LocHalf O F) (p : X →L[ℝ] Y →L[ℝ] Z) :
    LocHalf O (fun x => p (f x) (F x)) := by
  intro x hx
  obtain ⟨T,hT,_,hK⟩ := hf x hx
  obtain ⟨S,hS,_,hL⟩ := hF x hx
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hT hS)
  exact ⟨closedBall x r,closedBall_mem_nhds x hr,
    p.exists_holderOnWith_comp₂_of_isCompact (isCompact_closedBall x r) half_pos'
      (hK.mono (h.trans inter_subset_left)) (hL.mono (h.trans inter_subset_right))⟩

end LocHalf

def flux {O : Opens (E N)} (V : Field N) (u : W O) (D : E N → Form N)
    (e : E N) (x : E N) : E N :=
  (V x * precise u x) • e -
    (InnerProductSpace.toDual ℝ (E N)).symm ((D x).flip (preciseGrad u x))

lemma holder_flux (hu : LocHalf O (preciseGrad u)) (hd : RegularDirection O A e D)
    (hv : LocHalf O V) : LocHalf O (flux V u D e) := by
  obtain ⟨L,hL⟩ := hd.lip
  have hg := half_of_c1 (precise_smooth hu).1
  have h₁ := (hv.bilinear hg (ContinuousLinearMap.mul ℝ ℝ)).map
    (ContinuousLinearMap.toSpanSingleton ℝ e).lipschitzWith
  have hf : LipschitzWith 1 (fun B : Form N => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E N) (E N) ℝ).lipschitzWith
  have h₂ := (LocHalf.of_lip hL).map hf
  have h₃ := h₂.bilinear hu (ContinuousLinearMap.apply ℝ (E N →L[ℝ] ℝ)).flip
  have hi : LipschitzWith 1 (fun g : E N →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ (E N)).symm g) :=
    (InnerProductSpace.toDual ℝ (E N)).symm.lipschitzWith
  exact h₁.sub (h₃.map hi)

lemma inner_flux (V : Field N) (u : W O) (D : E N → Form N) (e x v : E N) :
    ⟪flux V u D e x,v⟫ = V x * precise u x * ⟪v,e⟫ - D x v (preciseGrad u x) := by
  rw [flux,inner_sub_left,real_inner_smul_left,InnerProductSpace.toDual_symm_apply,
    real_inner_comm v e]
  rfl

end Corner.Elliptic
