module
public import Resonant.Weave.Tracks

@[expose] public noncomputable section
namespace Corner.Weave
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q : Field N} {ι κ X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

open Gauge OuterPath Lens Finset
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {θ : Line} {α : ℕ → ℝ} {Y Z : ℕ → Piece N} {a h : ℝ}
variable {n l : ℕ}


structure Product (M : Setup N) (v : Normal) where
  R : Whorl.Branches M.P v
  V : OuterPath.Sequence N
  built : OuterPath.Built M V
  f : Piece N
  normal : NormalAt M f
  bound : Cost (id : Probe M → Probe M) expo 0 f
  rem : ∀ k : ℕ, Cost (id : Probe M → Probe M) expo (k+2) (f-pasted R V k)
  error : ∀ A : ℝ, Cost (id : Probe M → Probe M) expo A (residualOf f)

lemma make (M : Setup N) (hv : Calibrated v) : Nonempty (Product M v) := by
  obtain ⟨R,V,hV,hg,hn⟩ := finite_series M hv
  obtain ⟨θ,α,H⟩ := selection (M := M) hg
  exact ⟨R,V,hV,full _ _ _,H.normal (fun k p =>
    hn p.c p.member p.t p.D k p.h p.pos),H.bound,H.remainder,H.error⟩

def family (f : Piece N) : Refs N := fun d D =>
  if h : Geometry d then f ⟨d,h⟩ D else 0

lemma family_site (f : Piece N) (a : Site N) (D : Set (E N)) :
    family f a.d D = f a D := by rw [family,dite_eq_left a.valid]

lemma family_run (f : Piece N) (c : Sample.Path N) (D : Set (E N)) (t : ℝ) :
    family f (vary c.base.d c.g t) D = f (c.run t) D := family_site f (c.run t) D

namespace Product
variable (P : Product M v)
abbrev U := family P.f
abbrev W := Gauge.jets P.R

lemma inner (hv : Calibrated v) (hb : centralBand b) (k : ℕ) :
    Cost b expo (k+2) (P.f - innerPart P.R k) := by
  rw [← sub_add_sub_cancel _ (pasted P.R P.V k)]
  exact ((P.rem k).reindex b).add ((hb.paste hv P.R P.built k).loss expo_pos.le)

lemma outer (hv : Calibrated v) (hb : exterior b) (k : ℕ) :
    Cost b expo (k+2) (P.f - outerPart M P.V k) := by
  rw [← sub_add_sub_cancel _ (pasted P.R P.V k)]
  exact ((P.rem k).reindex b).add ((hb.paste hv P.R P.built k).loss expo_pos.le)

lemma boundary (hv : Calibrated v) (hb : exterior b) :
    Cost b expo 3 (P.f - (fixedField base + firstWall M)) := by
  rw [← sub_add_sub_cancel _ (outerPart M P.V 1)]
  exact ((P.outer hv hb 1).lower (by norm_num)).add ((Range.direct hb).leading P.built 1)

lemma regular (p : Track M) : RegularReferenceAt p.a.d (P.U p.a.d p.D) p.h := by
  rw [U,family_site]
  exact ⟨P.normal p,p.regular P.bound⟩

lemma common : CommonRegularity M.P.S M.P.Y P.U P.W := by
  filter_upwards [RefBuild.small] with h hh d hd D hD
  let a : Site N := ⟨d,M.P.compact.1 _ hd⟩
  let p : Track M := ⟨still a,hd,Or.inr rfl,D,hD,0,by simp,h,hh.1,hh.2.le⟩
  have he : p.a = a := still_run _ _
  have hr := P.regular p
  rw [he] at hr
  refine ⟨hr,fun g hg t ht => ?_⟩
  let c : Sample.Path N := ⟨a,g,M.P.directions.1 _ hd _ hg⟩
  let q : Track M := ⟨c,hd,Or.inl hg,D,hD,t,(abs_lt.mpr ht).le,h,hh.1,hh.2.le⟩
  refine ⟨P.regular q,fun x hx => ?_,fun j _ hy s => common_jets P.R hd hD hg t j hy s⟩
  change ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E N =>
    family P.f (vary c.base.d c.g z.1.1) D z.1.2 z.2) ((t,h),x)
  simp_rw [family_run P.f c]
  exact q.mixed P.bound hx

end Product

end Corner.Weave
