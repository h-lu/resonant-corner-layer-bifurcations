module
public import Resonant.FibreShape.Box
public import Resonant.ShapeBox.Gate
public import Resonant.ShapeBox.Correction
public import Resonant.ShapeBox.Hub
public import Resonant.ShapeBox.Cycle
public import Resonant.ShapeBox.Rotation
public import Resonant.ShapeFrame.Seed

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeBox.Gate
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
namespace AxialSample
variable (H : AxialSample B R d p)
include H

lemma scale_log (n : ℕ) :
    Path R (Spot p) false n (fun l u => (Rlog (time R l u))⁻¹) := by
  have ha : Cost R false (fun l => (Real.log (R.h l))⁻¹) :=
    Cost.of_le (Rate.const R zero_le_one) ((logarithm R).mono fun _ hl => abs_le.mpr hl.1)
  have he := (Run.fixed (n := n) ha).prod (H.instant n)
  have hh : IsCompact (Icc (-1:ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hf : ∀ p ∈ Icc (-1:ℝ) 1 ×ˢ ({0} : Set ℝ), ContDiffAt ℝ ∞ ratio p := by
    rintro ⟨a,b⟩ ⟨_,hb⟩
    change b = 0 at hb
    subst b
    exact (contDiffAt_fst.div (contDiffAt_const.add (contDiffAt_snd.mul contDiffAt_fst))
      (by simp)).pow 2
  apply (chain (a := Spot p) (F := fun i u => ((Real.log (R.h i))⁻¹,u.2.1))
    (JetPull.compact (a := fun i => ((Real.log (R.h i))⁻¹,(Spot p i).2.1)) hh hf
       ((logarithm R).mono fun _ hl => ⟨hl.1,rfl⟩) n) he).congr
  filter_upwards [logarithm R,R.pos] with l hl hp
  exact Eventually.of_forall fun u => ratio_eq hp hl.2 u.2.1

lemma gate (n : ℕ) : Path R (Spot p) false n
    (fun l u => switch (B.Y (shape d l u)) (time R l u) (axial u)) := by
  have ht : Path R (Spot p) false n (fun l u => axial u / Rlog (time R l u)) := by
    simp only [div_eq_mul_inv]
    exact (H.z_path n).mul (H.scale_log n)
  apply chain (G := fun _ => (Curve.gate : Line)) (hf := ht)
  apply compact (isCompact_Icc (a := (-2:ℝ)) (b := 2)) (fun _ _ => Curve.gate.contDiff.contDiffAt)
  filter_upwards [H.band,R.down.eventually Strip.log_pos] with l hl hp
  rw [time,show (Spot p l).2.1 = 0 from rfl,Real.exp_zero,mul_one]
  apply abs_le.mp
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hl
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Correction
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
open FlatForm (wt)

def axial_patch (B : AxialBlock v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (i j : Axis)
    (l : ι) (u : ShapeCut.Box) :=
  Strip.correction S (B.Y (shape d l u)) (time R l u) i j u.2.2

lemma axial_corrected (hs : S.L.potential = v.lower) (hd : B.Regular q.1 q.2)
    (he : ValidAt P q (z,x)) (i j : Axis) :
    Strip.correction S (B.Y q.1) q.2 i j (z,x) =
      switch (B.Y q.1) q.2 z * ShapeKinetic.axial_change B i j q (z,x) * wt q.2 i * wt q.2 j := by
  by_cases hp : InBand q.2 (z,x)
  · rw [← axial_change_eq B hp he]
    exact Band.restore hs (B.Y q.1) ⟨q.2,(z,x),hp⟩ i j
  have h₀ : switch (B.Y q.1) q.2 z = 0 := hd.off (le_of_not_ge hp)
  rw [Strip.correction,mask,h₀,zero_mul,zero_mul,zero_mul,zero_mul]
namespace AxialSample
variable (H : AxialSample B R d p)
include H

lemma weights (i : Axis) (n : ℕ) :
    Path R (Spot p) false n (fun l u => wt (time R l u) i) := by
  fin_cases i
  · exact Run.const _ _ _ 1
  · exact Run.const _ _ _ 1
  exact H.time_path _

lemma good :
    ∀ᶠ l in R.l, ∀ᶠ u in 𝓝 (Spot p l),
      ValidAt P (place d R l u) u.2.2 ∧ B.Regular (shape d l u) (time R l u) := by
  filter_upwards [R.down.eventually B.open_at,H.inner,H.shrink.eventually (axial_tube B)]
    with l ho hl ht
  have hh := Mixed.nearby ((ht _ (interior_subset hl) (p l).2).log B.family)
  let G (u : ShapeCut.Box) := ((shape d l u,angle u),time R l u * axial u)
  have hg : Continuous G := by unfold G shape time angle axial; fun_prop
  have he : G (Spot p l) = ((d l,(p l).2),R.h l*(p l).1) := by simp [G,shape,time,axial,angle]
  have hf := hg.continuousAt (x := Spot p l)
  have hp := (place_cont d R l).continuous.continuousAt (x := Spot p l)
  rw [ContinuousAt,he] at hf
  rw [ContinuousAt,place_spot] at hp
  exact (hf.eventually hh).and (hp.eventually (ho _ hl))

theorem correction (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Path R (Spot p) false n (axial_patch B S d R i j) := by
  apply ((((H.gate n).mul (H.axial_change i j n)).mul (H.weights i n)).mul (H.weights j n)).congr
  filter_upwards [H.good] with l hl
  exact hl.mono fun _ hu => axial_corrected hs hu.2 hu.1 i j
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Hub
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

lemma axial_embed_path (H : AxialSample B R d p) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (fun l => embed (p l)) := by
  have hf := (hub R n).clm (ContinuousLinearMap.fst ℝ Plane Orbit.Param)
  have hg := ((hub R n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)).clm
    (ContinuousLinearMap.fst ℝ Plane ℝ)
  exact (hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((hf.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (hg.add (Run.fixed (H.cost_z.prod H.cost_x))))

lemma axial_center (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) :
    AxialSample B R d (fun _ => 0) := by
  refine ⟨hd,Eventually.of_forall fun _ => ?_,Eventually.of_forall fun _ => ?_⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero,Rlog]; positivity
  exact ⟨le_rfl,Meridian.positive.le⟩

lemma axial_data (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) :
    OperatorJets.AxialDataAt B R (fun _ => (0:Hub)) (shift d R) (fun _ => Prod.snd) := by
  refine ⟨?_,Eventually.of_forall fun _ => rfl,?_,fun n =>
    (hub R n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)⟩
  · filter_upwards [hd,R.down.eventually B.open_at] with l hl hh
    rw [shift_zero]
    exact ⟨hh _ hl,Eventually.of_forall fun _ => (shift_smooth d R l).contDiffAt,
      Eventually.of_forall fun _ => contDiffAt_snd⟩
  intro n
  have hs := axial_center hd
  refine chain (G := place d R) ?_ (axial_embed_path hs n)
  simp only [embed_zero]
  exact hs.place_path n

def axial_field (B : AxialBlock v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (i j : Axis)
    (p : ι → Plane) (l : ι) (y : Hub) :=
  OperatorJets.axial_shifted B S i j (shift d R l) Prod.snd y (p l)

lemma axial_sample (H : AxialSample B R d p) (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (axial_field B S d R i j p) := by
  refine chain (G := axial_patch B S d R i j) ?_ (axial_embed_path H n)
  simp only [embed_zero]
  exact H.correction hs i j n
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Cycle
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

def axial_cycle (B : AxialBlock v P) (S : Scale) (i j : Axis) (x : ℝ)
    (q : {q : Plane // B.Regular q.1 q.2}) (z t : ℝ) :=
  Strip.correction S (B.Y q.val.1) q.val.2 i j (z,t+x)

lemma axial_periodic (B : AxialBlock v P) (S : Scale) (i j : Axis) :
    Function.Periodic (axial_cycle B S i j) period := by
  intro x
  funext q z t
  unfold axial_cycle
  rw [← add_assoc]
  exact (q.property.corrected S i j).per _ _

lemma axial_reduce {l₀ : ι} (hd : B.OpenAt (d l₀) (R.h l₀)) (h₀ : 0 < R.h l₀) (S : Scale)
    (i j : Axis) (p : Plane) :
    ∃ c ∈ Icc (0:ℝ) 1, ∃ q : Plane, InBand (R.h l₀) q ∧ q.2 ∈ Icc 0 period ∧
      ∀ᶠ y : Hub in 𝓝 0,
        OperatorJets.axial_shifted B S i j (shift d R l₀) Prod.snd y p =
          c * OperatorJets.axial_shifted B S i j (shift d R l₀) Prod.snd y q := by
  have hh := (shift_smooth d R l₀).continuous.continuousAt (x := 0)
  rw [ContinuousAt,shift_zero] at hh
  have ho : ∀ᶠ y in 𝓝 (0:Hub), B.Regular (shift d R l₀ y).1 (shift d R l₀ y).2 :=
    hh.eventually hd
  by_cases hp : InBand (R.h l₀) p
  · obtain ⟨x,hx,he⟩ := (axial_periodic B S i j).exists_mem_Ico₀ Meridian.positive p.2
    refine ⟨1,right_mem_Icc.mpr zero_le_one,(p.1,x),hp,Ico_subset_Icc_self hx,?_⟩
    filter_upwards [ho] with y hy
    rw [one_mul]
    exact congrFun (congrFun (congrFun he ⟨_,hy⟩) (y.2.1.1+p.1)) y.2.1.2
  refine ⟨0,left_mem_Icc.mpr zero_le_one,(0,0),?_,left_mem_Icc.mpr Meridian.positive.le,?_⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero,Rlog]; positivity
  have ht : Tendsto (fun y => 2 * Rlog (shift d R l₀ y).2) (𝓝 (0:Hub)) (𝓝 (2*Rlog (R.h l₀))) :=
    ((OpTime.log_smooth h₀).continuousAt.tendsto.comp ((continuous_snd.tendsto (d l₀,R.h l₀)).comp hh)).const_mul 2
  have hu : Tendsto (fun y : Hub => |(y.2.1+p).1|) (𝓝 0) (𝓝 |p.1|) := by
    have hc : Continuous (fun y : Hub => |(y.2.1+p).1|) := by fun_prop
    simpa only [Prod.snd_zero,Prod.fst_zero,zero_add] using hc.tendsto 0
  filter_upwards [ho,ht.eventually_lt hu (lt_of_not_ge hp)] with y hy he
  rw [zero_mul]
  exact (hy.corrected S i j).off _ (not_le_of_gt he)
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Rotation
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

lemma axial_fields (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (hs : S.L.potential = v.lower) :
    OperatorJets.AxialFields B S R (fun _ => (0:Hub)) (shift d R) (fun _ => Prod.snd) := by
  intro i j p n
  let G (l : ι) (s : ℝ × Plane) :=
    s.1 ∈ Icc (0:ℝ) 1 ∧ InBand (R.h l) s.2 ∧ s.2.2 ∈ Icc 0 period ∧
      ∀ᶠ y in 𝓝 (0:Hub), axial_field B S d R i j p l y =
        s.1 * OperatorJets.axial_shifted B S i j (shift d R l) Prod.snd y s.2
  have he : ∀ᶠ l in R.l, ∃ s, G l s := by
    filter_upwards [R.down.eventually B.open_at,hd,R.pos] with l ho hl hp
    obtain ⟨c,hc,q,hq,hx,he⟩ := axial_reduce (R := R) (d := d) (l₀ := l) (ho _ hl) hp S i j (p l)
    exact ⟨(c,q),hc,hq,hx,he⟩
  let a (l : ι) := if h : ∃ s, G l s then h.choose else 0
  have ha : ∀ᶠ l in R.l, G l (a l) := he.mono fun l hl => by
    rw [show a l = hl.choose from dite_eq_left hl]
    exact hl.choose_spec
  have hp : AxialSample B R d (fun l => (a l).2) :=
    ⟨hd,ha.mono fun _ h => h.2.1,ha.mono fun _ h => h.2.2.1⟩
  have hc : Cost R false (fun l => (a l).1) := by
    apply Cost.of_le (Rate.const R zero_le_one)
    filter_upwards [ha] with l hl
    rw [Real.norm_of_nonneg hl.1.1]
    exact hl.1.2
  exact ((Run.fixed hc).mul (axial_sample hp hs i j n)).congr (ha.mono fun _ h => h.2.2.2)

def axial_moved (B : AxialBlock v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (M : ι → ℕ) (l : ι) :=
  OperatorJets.axial_moved B S (M l) (shift d R l) Prod.snd

theorem axial_rotation (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (hs : S.L.potential = v.lower)
    {M : ι → ℕ} (hm : Cost R false (fun l => (M l:ℝ))) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (axial_moved B S d R M) :=
  OperatorJets.axial_moved_path (axial_data hd) (axial_fields hd hs) hm n

lemma axial_regular (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (S : Scale) (M : ι → ℕ) :
    ∀ᶠ l in R.l, ContourJets.Regular (axial_moved B S d R M l) 0 :=
  (axial_data hd).reg.mono fun l h => OperatorJets.axial_moved_regular h.1 h.2.1 h.2.2 S (M l)

lemma axial_moved_zero {M : ι → ℕ} {l : ι} (ht : Strip.Valid (B.Y (d l)) (R.h l)) (S : Scale) :
    axial_moved B S d R M l 0 = B.op S (M l) (d l,R.h l) := by
  rw [axial_moved,OperatorJets.axial_moved,shift_zero]
  exact (PairOrbit.matches_op ht S (M l) 0).zero
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeFrame.Seed
namespace Corner.ShapeFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Quartic Compass
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : Meridian.H}
open Passage (ix)
open ShapePair (Rim Marks)
variable {V : Revolution} {B : ShapeStrip.AxialBlock v V} {ρ δ A : ℝ}

def axial_waves (B : ShapeStrip.AxialBlock v V) (ρ : ℝ) : Traveling := chosen v (B.Y ρ) (B.levels ρ)
end Corner.ShapeFrame
