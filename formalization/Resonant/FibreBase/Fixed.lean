module
public import Resonant.OrbitJet.Reduction
public import Resonant.FibreSpectrum.Fields
public import Resonant.FibreAction.Rotation

@[expose] public noncomputable section
namespace Corner.FibreBase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}

abbrev sectionRef (k j : ℕ) (Y : Family (k+1+j)) := retract Y (sectionMap k j)

lemma sect_smooth (hd : Geometry δ) (hp : HalfSpace δ)
    (hs : SmoothN (rotated δ j r) Y) : SmoothN (rotated δ j r) (sectionRef k j Y) := by
  filter_upwards [hs,Zoom.smoothN hs] with h hy hh
  have hc := (Rotation.classical_iff hd hp (sectionValue k j Y h) r j).mpr
    (sect_field hd hp hh.1)
  refine ⟨hc.2,fun x hx => ?_⟩
  exact (hy.2 _ (sect_mem hp r j hx)).comp
    (f := fun p : ℝ × E (k+1+j) => (p.1,sectionMap k j p.2)) (h,x)
    (contDiffAt_fst.prodMk ((sect_reg hp hx).comp (f := Prod.snd) (h,x) contDiffAt_snd))

lemma sect_fixed (Y : Family (k+1+j)) (h : ℝ) : Rotary.Fixed δ j r (sectionRef k j Y h) := by
  intro x _ y _ he
  simp only [sectionRef,retract,sectionMap,Function.comp_apply,he]

lemma eventually_at (B : Base N) (hs : SmoothN B.d U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Crossing.At B U h := by
  filter_upwards [hs,Zoom.smoothN hs,eventually_mem_nhdsWithin] with h hy hh hp
  exact ⟨hp,hh.1,hy.2⟩

structure Prepared (G : Symmetries B) (U : Family N) (R : Regime ι) : Prop where
  regular : ∀ᶠ i in R.l, Crossing.At B U (R.h i)
  fixed : ∀ᶠ i in R.l, ref B U (R.h i) ∈ G.fixed
  growth : ∀ n, Away.Jets R false n (fun i => ref B U (R.h i))

lemma prepare (hv : Calibrated v) (hd : Geometry δ) (hp : HalfSpace δ) (hj : 1 ≤ j)
    (ha : Geometry (rotated δ j r)) (hD : Label δ Γ)
    (hu : Reference v (rotated δ j r) (quotient (k+1) j ⁻¹' Γ) Y) (S : Regime ℝ) :
    Prepared (rotations ha) (sectionRef k j Y) S := by
  let B := domain ha
  let U := sectionRef k j Y
  have hs := sect_smooth hd hp hu.1
  have ht := S.down.eventually (eventually_at B hs)
  refine ⟨ht,?_,fun n => ?_⟩
  · filter_upwards [ht] with i hi
    exact (fixed_iff (ref_real hi)).mpr (sect_fixed Y _)
  have hV := S.down.eventually (Zoom.smoothN hu.1)
  have hY := S.down.eventually (Zoom.smoothN hs)
  have hr := hV.mono fun _ hi => trace_eq B hi.2
  have h₀ := hY.mono fun _ hi => trace_eq B hi.2
  have h₁ : ∀ᶠ i in S.l, Smooth B.d.closed (Y (S.h i) - U (S.h i)) :=
    (hV.and hY).mono fun _ hi x hx => (hi.1.2 x hx).sub (hi.2.2 x hx)
  have h₂ : ∀ᶠ i in S.l, Reduce.Realizes B (Y (S.h i) - U (S.h i))
      (ref B Y (S.h i) - ref B U (S.h i)) := by
    filter_upwards [hr,h₀] with i h₃ h₄
    exact Reduce.Realizes.sub h₃ h₄
  have h₃ := Away.Jets.of_spatial h₁ h₂ (Retract.spatial hv hd hp hj ha hD hu S) n
  have h₄ := reference_jets (R := S) hu.1 hu.2.2.1 hu.2.1 hr n
  apply (h₄.sub h₃.bounded).congr
  filter_upwards with i
  exact (sub_sub_cancel _ _).symm

end Corner.FibreBase
