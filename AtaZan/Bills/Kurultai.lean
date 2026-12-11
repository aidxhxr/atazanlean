import AtaZan.Charter
/-! Enlarge the Kurultai to one hundred and fifty deputies, in the Russian text only. -/
namespace AtaZan

bill Kurultai150 "The Kurultai has one hundred and fifty deputies" where
  in a53 replace "ста сорока пяти депутатов" with "ста пятидесяти депутатов"

#lint Kurultai150
#test Kurultai150

end AtaZan
