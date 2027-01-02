module
public import Resonant.OrbitJet.Composition

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}
open Away Folds Mixed
variable {B : Base N} {R : Regime ι} {Y : ι → Field N} {b₀ : Bool}
  {Φ : E N → E N}

def retract (U : Family N) (Φ : E N → E N) : Family N := fun h => U h ∘ Φ

lemma estimate (B : Base N) (hu : Reference v B.d D U)
    (hΦ : ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ Φ y) (hm : MapsTo Φ B.d.closed B.d.closed)
    (hs : FlatOnSet R (fun _ => B.d.closed) (fun i => U (R.h i) - retract U Φ (R.h i))) (n : ℕ) :
    Spatial R true B.d n (fun i => U (R.h i) - retract U Φ (R.h i)) := by
  have ht := (R.down.eventually (smoothN hu.1)).mono fun _ h => h.2
  have hy : ∀ᶠ i in R.l, Smooth B.d.closed (U (R.h i) - retract U Φ (R.h i)) :=
    ht.mono fun _ hi y h => (hi _ h).sub ((hi _ (hm h)).comp y (hΦ _ h))
  have he := hy.mono fun _ h => Away.trace_eq B h
  exact (interpolate hy he hs (poly B.ok ht (reference B hu R) hΦ hm) n).spatial hy he

lemma value_cost (B : Base N) (hu : Reference v B.d D U) (R : Regime ι) :
    Cost (onSet R B.d.closed) false (Locality.eval (U ∘ R.h)) := by
  have hs := R.down.eventually (smoothN hu.1)
  have he := hs.mono fun _ h => Away.trace_eq B h.2
  exact point_cost Subset.rfl he (Away.reference_jets (R := R) hu.1 hu.2.2.1 hu.2.1 he 0)

lemma residual_cost (B : Base N) (hu : Reference v B.d D U)
    (hΦ : ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ Φ y) (hm : MapsTo Φ B.d.closed B.d.closed)
    (hs : FlatOnSet R (fun _ => B.d.closed) (fun i => U (R.h i) - retract U Φ (R.h i))) :
    FlatOnSet R (fun _ => B.d.closed) (residual B.d (retract U Φ) ∘ R.h) := by
  let S := onSet R B.d.closed
  let V := retract U Φ
  let Y (i) := U (R.h i) - V (R.h i)
  have ht := (R.down.eventually (smoothN hu.1)).mono fun _ h => h.2
  have hr : Cost S true (Locality.eval (residual B.d U ∘ R.h)) :=
    flat_iff.mp fun K => R.down.eventually (residual_value hu.2.1 K)
  have hx := on_mem R B.d.closed
  have hl : Cost S true (Locality.eval (Lap ∘ Y)) := by
    obtain ⟨A,hA,he⟩ := estimate B hu hΦ hm hs 2
    have hh : Rate S true (A ∘ Prod.fst) := fun K => (on_fst _ _).eventually (hA K)
    apply Cost.of_le ((Rate.const S (Nat.cast_nonneg (α := ℝ) N)).prod hh ?_)
    · filter_upwards [hx,(on_fst _ _).eventually he] with z hz hi
      exact (lap_norm _ _).trans (mul_le_mul_of_nonneg_left (hi _ hz) (by positivity))
    filter_upwards [hx,(on_fst _ _).eventually he] with z hz hi
    exact (norm_nonneg _).trans (hi _ hz)
  have hw : Cost S true (Locality.eval Y) := flat_iff.mp hs
  have hu₀ := value_cost B hu R
  have hm₀ : Cost S false (fun z => B.d.p z.2) :=
    (JetPull.compact B.ok.compact B.ok.mean_smooth hx 0).val
  have hg := (hu₀.sub hm₀).add ((hu₀.sub hw.bounded).sub hm₀)
  apply flat_iff.mpr
  apply (hr.add (hl.mul_left (Cost.h S)) |>.sub
    ((hw.mul hg).mul (Cost.power S (-2)))).congr
  filter_upwards [hx,S.pos,(on_fst _ _).eventually ht] with z hz hp hi
  have hd : 0 < R.h z.1 := hp
  have he : Lap (Y z.1) z.2 = Lap (U (R.h z.1)) z.2 - Lap (V (R.h z.1)) z.2 :=
    lap_sub ((hi _ hz).of_le (by simp)) (((hi _ (hm hz)).comp z.2 (hΦ _ hz)).of_le (by simp))
  simp only [Locality.eval,Function.comp_apply,residual,F,he]
  change (-(R.h z.1 ^ 3) * Lap (V (R.h z.1)) z.2 + (V (R.h z.1) z.2 - B.d.p z.2)^2 -
    B.d.q z.2 ^ 2) / R.h z.1 ^ 2 = _
  simp only [Y,Pi.sub_apply,show S.h z = R.h z.1 from rfl,Real.rpow_neg hd.le,Real.rpow_ofNat]
  field_simp
  ring

end Corner.OrbitJet
