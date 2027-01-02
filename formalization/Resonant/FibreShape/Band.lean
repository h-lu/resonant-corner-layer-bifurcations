module
public import Resonant.FibreShape.Block

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Set Filter Topology Asymptotics Band Strip
open scoped ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {v : Normal} {P : Revolution} {ρ : ℝ}
namespace ShapeStrip.AxialBlock
variable (B : AxialBlock v P)

lemma bound (hr : ρ ∈ B.K) : Band.Tube v (B.Y ρ) := by
  have hm := B.smooth (B.inside hr)
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), B.θ (h / B.α 0) = 1 := by
    have ht : Tendsto (fun h : ℝ => h / B.α 0) (𝓝[>] 0) (𝓝 (0/B.α 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const _
    rw [zero_div] at ht
    exact ht.eventually B.choice.cut.2.2.1
  let F := fun q : Point => ∑' j, scaledTerm B.Y (ShapeDefect.shaped B.profile) B.θ B.α j ρ q.h q.p.1 q.p.2
  let G := fun q : Point => q.h * (B.Y ρ).first q.p.1 q.p.2
  have hd : (fun q => F q - G q) =O[limit] Point.h := by
    apply IsBigO.of_bound 2
    filter_upwards [pos,tend.eventually ht,
      tend.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))] with q hq hc hsmall
    have hg : G q = scaledTerm B.Y (ShapeDefect.shaped B.profile) B.θ B.α 0 ρ q.h q.p.1 q.p.2 := by
      simp only [G,scaledTerm,hc,one_mul,Nat.zero_add,pow_one]
      rfl
    rw [hg,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq]
    apply series hq hsmall
    intro j
    have ha := B.choice.toChosen.estimate hr hq q.inside q.p.2 j 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.exp_zero,mul_one] at ha
    exact ha
  have hf : F =O[limit] T := (hd.trans (Band.he.trans et)).congr_of_sub.mpr (first_bound hm)
  apply tube_of_diff (frame hm)
  refine (hf.const_mul_left 2).congr' ?_ EventuallyEq.rfl
  filter_upwards with q
  have hz := B.profiles.lead_term ρ q.p.2 ((B.Y ρ).a q.p.2 * q.p.1)
  change B.profile 0 (ρ,q.p.2) ((B.Y ρ).a q.p.2 * q.p.1) =
    v.lower (_ / (B.Y ρ).a q.p.2) / ((B.Y ρ).a q.p.2)^2 at hz
  rw [mul_div_cancel_left₀ _ ((frame hm).pos _).ne'] at hz
  change _ = 2 * (B.profile 0 (ρ,q.p.2) ((B.Y ρ).a q.p.2 * q.p.1) + F q) - _
  rw [hz]
  ring

lemma torus (hr : ρ ∈ B.K) : AxialTorusModel v P ρ (B.Y ρ) := by
  obtain ⟨hy,hy'⟩ := ShapeAngle.reparametrize B.family (B.inside hr)
  exact ⟨B.smooth (B.inside hr),rfl,rfl,fun _ => rfl,⟨ShapeAngle.inverse P ρ,hy,hy',rfl,rfl⟩,
    B.bound hr⟩

lemma jets (hr : ρ ∈ B.K) {ι : Type} (R : Away.Regime ι) :
    TubeJets.Controlled R (fun i => Strip.pot (B.Y ρ) (R.h i)) := by
  intro u hu n
  have hw : JetPull.Tube R (fun i => TubeJets.slice (u i)) :=
    hu.mono fun _ hi => Strip.in_box hi
  have ht := ShapeWindow.axial_path B.choice B.profiles B.family B.inside hr
    (hw.near (JetPull.Near.self R _)) n
  have he := Mixed.Run.pre (σ := fun i => TubeJets.slice (u i)) TubeJets.freeze ht
  refine (Mixed.Run.pre (σ := u) TubeJets.slice he).congr ?_
  refine Eventually.of_forall fun i => Eventually.of_forall fun p => ?_
  change _ = ShapeSum.raw P B.profile B.θ B.α ρ (Corner.timeH (R.h i) 0) p.1 p.2
  simp only [Corner.timeH,Real.exp_zero,mul_one]
  rfl

end ShapeStrip.AxialBlock

end Corner
