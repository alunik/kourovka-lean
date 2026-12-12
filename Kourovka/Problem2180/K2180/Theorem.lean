import K2180.Commit
import K2180.WitnessStore
import K2180.RecursionPlace

/-! An entrance with recurrent movement admits a conjugator valid
on an entire child stage. Diagonalization then gives a marked group. -/
namespace K2180

theorem install (A : Base.Alphabet) : Arena.Install A := by
  intro B z hz w hw
  obtain ⟨D⟩ := Arena.Entrance.exists_of_witnesses B z hz w hw
  obtain ⟨M,F,t₀,Y,E,L,y,hy,b,C,hC,a,G,repeated⟩ := D.before
  have : Countable (D.G.positive w t₀) := D.countable_calls t₀
  obtain ⟨p,hp,_,read⟩ := b.terminals.store b.d.ctrl.ins b.d.ctrl.outs b.d.ctrl.good
    b.d.common G repeated (Witness.wide D M) (Witness.pos D) b.chart B.access
  obtain ⟨s,hs,d,t,ports,held,anchor⟩ := D.commit M F hy b hC ⟨p,hp,read⟩
  exact (D.equipped M F E).place hs d t ports held anchor

/-- Kourovka Notebook 21.80, asked by Lodha and Navas. -/
theorem answer : Question := by
  obtain ⟨A⟩ := Base.available
  exact Arena.answer (install A)

#print axioms install
#print axioms answer
end K2180
